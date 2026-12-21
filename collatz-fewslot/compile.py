#!/usr/bin/env python3
"""Compile a permutation branching program onto found blocks, and check it by running Collatz seeds.

A source program is a list of instructions (var, alpha, beta): apply alpha if input bit `var` is 0, else beta
(permutations of the n logical states, tuples, slot i -> p[i]). A library maps (k, s) to {perm: C} for one
encoding. Each instruction becomes one chunk (k, s) with two possible constants C0, C1 chosen by the input bit,
so the chunk layout is the same for every input and the seed can be packed as in Section 6 of the draft.

The compiler keeps a frame pi (logical L sits in physical slot pi[L]) and needs, for frame pi,
    sigma1^{-1} o sigma0 = pi o beta^{-1} o alpha o pi^{-1};
it picks the cheapest (k, s) offering such a pair. See groups.py for the derivation.

  python3 compile.py results/n5_c1.jsonl --random 40   (compile and check 40 random programs)
"""

from __future__ import annotations

import argparse
import json
import random
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from groups import ident, inv, mul  # noqa: E402
from ladder import Encoding, run_program  # noqa: E402


def load_library(paths, enc: Encoding | None = None):
    lib = defaultdict(dict)
    found_enc = None
    for p in paths:
        for line in open(p):
            d = json.loads(line)
            if d["type"] != "hit":
                continue
            e = Encoding(tuple(d["b"]), tuple(d["a"]))
            if enc is not None and e != enc:
                continue
            if found_enc is None:
                found_enc = e
            elif e != found_enc:
                continue
            g = tuple(d["g"])
            cur = lib[(d["k"], d["s"])].get(g)
            if cur is None or abs(d["C"]) < abs(cur):
                lib[(d["k"], d["s"])][g] = d["C"]
    return found_enc, dict(lib)


def build_index(lib):
    """difference -> list of (k, s, sigma0, sigma1), cheapest k first."""
    idx = defaultdict(list)
    for (k, s), perms in sorted(lib.items()):
        P = list(perms)
        for s0 in P:
            for s1 in P:
                d = mul(s0, inv(s1))  # sigma1^{-1} o sigma0
                idx[d].append((k, s, s0, s1))
    for d in idx:
        idx[d].sort(key=lambda t: t[0])
    return idx


def compile_program(prog, lib, n):
    """Return (chunks, frame_final) or raise. chunks: list of (var, (k, s, C0), (k, s, C1))."""
    idx = build_index(lib)
    pi = ident(n)
    chunks = []
    for var, alpha, beta in prog:
        want = mul(mul(mul(inv(pi), alpha), inv(beta)), pi)  # pi o beta^{-1} o alpha o pi^{-1}
        opts = idx.get(want)
        if not opts:
            raise ValueError(f"no block pair with difference {want}")
        k, s, s0, s1 = opts[0]
        chunks.append((var, (k, s, lib[(k, s)][s0]), (k, s, lib[(k, s)][s1])))
        pi = mul(mul(inv(alpha), pi), s0)  # sigma0 o pi o alpha^{-1}
    return chunks, pi


def load_forms(paths):
    """Libraries for blocks between slot forms: {(src, dst): {(k, s): {perm: C}}} (src, dst are Encodings)."""
    libs = defaultdict(lambda: defaultdict(dict))
    for p in paths:
        for line in open(p):
            d = json.loads(line)
            if d["type"] != "hit":
                continue
            src = Encoding(tuple(d["b"]), tuple(d["a"]))
            dst = Encoding(tuple(d["B"]), tuple(d["A"])) if "A" in d else src
            g = tuple(d["g"])
            cur = libs[(src, dst)][(d["k"], d["s"])].get(g)
            if cur is None or abs(d["C"]) < abs(cur):
                libs[(src, dst)][(d["k"], d["s"])][g] = d["C"]
    return {key: dict(v) for key, v in libs.items()}


def compile_dp(prog, libs, n, start, end=None):
    """Cheapest compilation over every frame and every sequence of slot forms (exact dynamic programming over the
    states (frame, form); at most n! times the number of forms). Returns (chunks, frame, form, cost) where chunks
    are (var, (k, s, C0), (k, s, C1), src_form, dst_form). end: require this final form."""
    idx = {key: build_index(lib) for key, lib in libs.items()}
    forms_from = defaultdict(list)
    for (src, dst) in libs:
        forms_from[src].append(dst)
    dp = {(ident(n), start): (0, None)}  # state -> (cost, back pointer)
    layers = []
    for var, alpha, beta in prog:
        new = {}
        for (pi, f), (cost, _) in dp.items():
            want = mul(mul(mul(inv(pi), alpha), inv(beta)), pi)
            for f2 in forms_from[f]:
                seen_frames = {}
                for k, s, s0, s1 in idx[(f, f2)].get(want, ()):
                    pi2 = mul(mul(inv(alpha), pi), s0)
                    if pi2 in seen_frames:
                        continue  # options are sorted by k, the first is cheapest for this frame
                    seen_frames[pi2] = 1
                    c = cost + k
                    key = (pi2, f2)
                    if key not in new or c < new[key][0]:
                        new[key] = (c, ((pi, f), (var, k, s, s0, s1, f, f2)))
        if not new:
            raise ValueError("no compilation")
        layers.append(new)
        dp = new
    finals = [(c, st) for st, (c, _) in dp.items() if end is None or st[1] == end]
    cost, state = min(finals, key=lambda t: t[0])
    chunks = []
    for layer in reversed(layers):
        _, (prev, (var, k, s, s0, s1, f, f2)) = layer[state]
        lib = libs[(f, f2)][(k, s)]
        chunks.append((var, (k, s, lib[s0]), (k, s, lib[s1]), f, f2))
        state = prev
    chunks.reverse()
    pi, form = min(((st, c) for st, (c, _) in dp.items() if end is None or st[1] == end), key=lambda t: t[1])[0]
    return chunks, pi, form, cost


def evaluate_source(prog, bits, n):
    p = ident(n)
    for var, alpha, beta in prog:
        p = mul(p, beta if bits[var] else alpha)
    return p


def check(prog, lib, enc: Encoding, nvars: int, trials: int, rng) -> int:
    chunks, pi = compile_program(prog, lib, enc.n)
    cost = sum(c0[0] for _, c0, _ in chunks)
    for _ in range(trials):
        bits = [rng.randint(0, 1) for _ in range(nvars)]
        blocks = [c1 if bits[var] else c0 for var, c0, c1 in chunks]
        want = evaluate_source(prog, bits, enc.n)
        L0 = rng.randrange(enc.n)
        phys_end = run_program(enc, blocks, L0)  # start frame is the identity
        assert phys_end == pi[want[L0]], (bits, L0, phys_end, pi[want[L0]])
    return cost


def barrington_and(vars_, target):
    """Barrington's program on 5 states for AND of the variables vars_ (a power of two of them): the product is
    `target` (a 5-cycle) if every bit is 1, else the identity. Built from commutators of 5-cycles."""
    from itertools import permutations
    from groups import cycle_type
    if len(vars_) == 1:
        return [(vars_[0], ident(5), tuple(target))]
    fives = [p for p in permutations(range(5)) if cycle_type(p) == (5,)]
    h = len(vars_) // 2
    for s in fives:
        for t in fives:
            if mul(mul(mul(s, t), inv(s)), inv(t)) == tuple(target):
                return (barrington_and(vars_[:h], s) + barrington_and(vars_[h:], t)
                        + barrington_and(vars_[:h], inv(s)) + barrington_and(vars_[h:], inv(t)))
    raise ValueError("no commutator")


def readout_chunk(enc: Encoding, slot_yes: int, slot_no: int):
    """(j, rho): for every H = rho mod 2^{j+1}, T^j(X_yes(H)) is odd and T^j(X_no(H)) is even."""
    for j in range(0, 64):
        M = 1 << (j + 1)
        for rho in range(M):
            xy = (enc.b[slot_yes] + pow(3, enc.a[slot_yes]) * rho) % M
            xn = (enc.b[slot_no] + pow(3, enc.a[slot_no]) * rho) % M
            from ladder import run as _run
            if _run(xy, j)[0] % 2 == 1 and _run(xn, j)[0] % 2 == 0:
                return j, rho
    raise ValueError("no readout chunk")


def seed_for_F(enc: Encoding, blocks, start: int, slot_yes: int, slot_no: int, end_enc: Encoding | None = None) -> int:
    """The integer x of Section 6: F(x) = T^{bitlength(x)}(x) mod 2 is 1 iff the token ends in slot_yes
    (given that it ends in slot_yes or slot_no). Uses the readout chunk and the six-step prefix.
    end_enc: the slot form after the last block (default: enc)."""
    from ladder import PREFIX, compose
    j, rho = readout_chunk(end_enc or enc, slot_yes, slot_no)
    K, S, C = compose(list(blocks) + [(j + 1, 0, rho)])
    Kp = K - 1  # parity at time K-1 = K_program + j is fixed by the residue mod 2^K
    M = 1 << K
    H0 = (C * pow(pow(3, S, M), -1, M)) % M
    y = (enc.b[start] + pow(3, enc.a[start]) * H0) % M  # residue mod 2N, N = 2^Kp
    N = 1 << Kp
    cs = {c: b for b, c in PREFIX}
    y0 = y + ((9 * N // 2 - y + M - 1) // M) * M  # smallest representative >= 9N/2
    for cand in (y0, y0 + M):
        if 9 * N // 2 <= cand < 9 * N and cand % 3:
            q, c = divmod(cand, 9)
            x = 64 * q + cs[c]
            if x.bit_length() == Kp + 6:
                return x
    raise ValueError("no seed of the right length")


def F(x: int) -> int:
    from ladder import run as _run
    return _run(x, x.bit_length())[0] % 2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="+")
    ap.add_argument("--random", type=int, default=20)
    ap.add_argument("--length", type=int, default=12)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    enc, lib = load_library(args.files)
    n = enc.n
    rng = random.Random(args.seed)
    from itertools import permutations
    from groups import cycle_type
    P = list(permutations(range(n)))
    fives = [p for p in P if cycle_type(p) == (n,)]
    costs = []
    for _ in range(args.random):
        nv = 4
        prog = []
        for _ in range(args.length):
            a = rng.choice(P)
            g = rng.choice(fives)  # Barrington-type instruction: difference is an n-cycle
            b = mul(a, g)
            prog.append((rng.randrange(nv), a, b))
        costs.append(check(prog, lib, enc, nv, 4, rng))
    print(f"{args.random} random programs of {args.length} n-cycle instructions compiled and checked by direct "
          f"Collatz runs; steps per instruction: min {min(costs) / args.length:.1f}, "
          f"mean {sum(costs) / len(costs) / args.length:.1f}, max {max(costs) / args.length:.1f}")


if __name__ == "__main__":
    main()
