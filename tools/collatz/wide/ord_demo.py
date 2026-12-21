"""Section 6 of the draft on real numbers: Collatz parity decides ORD.

ORD: given a directed line on n vertices and vertices a, b, does a strictly
precede b?  The draft walks a token over labels (v, d, f) (vertex, direction,
flag), toggles the flag when the token passes b moving forward, and then undoes
the walk.  The token ends at (0,0,0) or (0,0,1).

This script compiles that program once for a given n (the advice for that input
length), then for every ORD instance on n vertices computes the control bits,
packs the seed x and evaluates F(x) = T^bitlength(x)(x) mod 2 directly.

    python3 ord_demo.py --n 3
"""

import argparse
import itertools
import json
import time

from wide import Compiler, F, pack, seed_from_y

# ---------------------------------------------------------------- the ORD program


def ord_program(n, undo=True, trim=False):
    """Return a list of operations on labels (v, d, f).

    trim (only without undo): start the token at (a,0,0), chosen by the input through
    the start record, instead of transposing vertices 0 and a; and walk n-1 rounds,
    which already visit every strict successor of a.

    ("swap", L1, L2, ctrl): transposition controlled by ctrl(instance) -> bool
    ("relabel", perm): fixed permutation of labels (free: only renames records)
    """
    labels = [(v, d, f) for v in range(n) for d in (0, 1) for f in (0, 1)]
    ops = []
    for v in range(1, n) if not trim else ():
        for d in (0, 1):
            for f in (0, 1):
                ops.append(("swap", (0, d, f), (v, d, f), ("a", v)))
    flip = {L: (L[0], 1 - L[1], L[2]) for L in labels}
    walk = []
    for _ in range(n - 1 if trim else n):
        for v in range(n):
            for v2 in range(n):
                if v != v2:
                    for f in (0, 1):
                        walk.append(("swap", (v, 0, f), (v2, 1, f), ("edge", v, v2)))
        walk.append(("relabel", flip))
        for v in range(n):
            walk.append(("toggle", (v, 0, 0), (v, 0, 1), ("b", v)))
    ops += walk
    if undo:
        # undo every vertex and direction operation in reverse order, keep the flag toggles
        ops = ops + [op for op in reversed(ops) if op[0] != "toggle"]
    return labels, [("swap",) + op[1:] if op[0] == "toggle" else op for op in ops]


def ctrl_value(ctrl, inst):
    order, a, b = inst
    if ctrl[0] == "a":
        return a == ctrl[1]
    if ctrl[0] == "b":
        return b == ctrl[1]
    v, v2 = ctrl[1], ctrl[2]
    i = order.index(v)
    return i + 1 < len(order) and order[i + 1] == v2


def instances(n):
    for order in itertools.permutations(range(n)):
        for a in range(n):
            for b in range(n):
                yield (order, a, b)


def truth(inst):
    order, a, b = inst
    return order.index(a) < order.index(b)


def simulate(labels, ops, inst, trim=False):
    """Logic-level check of the program: where does the token end?  (Its flag is the answer.)"""
    tok = (inst[1], 0, 0) if trim else (0, 0, 0)
    for op in ops:
        if op[0] == "relabel":
            tok = op[1][tok]
        elif ctrl_value(op[3], inst) and tok in (op[1], op[2]):
            tok = op[2] if tok == op[1] else op[1]
    return tok


# ---------------------------------------------------------------- compilation


def expand(labels, ops, order):
    """Turn label operations into controlled adjacent swaps on exponent positions.

    `order` is a sort key for labels or an explicit {label: position} map.
    Returns (list of (position, ctrl)), label->position map at the end, the initial
    label->position map, and the transpositions as (i, j, ctrl)."""
    if callable(order):
        pos = {L: i for i, L in enumerate(sorted(labels, key=order))}
    else:
        pos = dict(order)
    start = dict(pos)
    out = []
    trans = []
    for op in ops:
        if op[0] == "relabel":
            pos = {op[1][L]: p for L, p in pos.items()}
            continue
        _, L1, L2, ctrl = op
        i, j = sorted((pos[L1], pos[L2]))
        # transposition (i j) = s_i s_{i+1} ... s_{j-1} ... s_{i+1} s_i, every swap enabled together
        seq = list(range(i, j)) + list(range(j - 2, i - 1, -1))
        out += [(p, ctrl) for p in seq]
        trans.append((i, j, ctrl))
    return out, pos, start, trans


def predicted_cost(seq, w, S):
    """Cost model of README.md: a swap at position p costs about S*max(8*(above), 2*(below))."""
    return sum(S * max(8 * (w - 2 - p), 2 * p) + 60 for p, _ in seq)


def predicted_walk_cost(trans, w, S):
    """One merge per transposition (walk mode): the far merge is set by the lowest and
    highest switch of the walk, plus a short local merge before each switch."""
    return sum(S * max(8 * (w - 2 - i), 2 * (j - 1)) + (2 * (j - i) - 1) * (10 * S + 60)
               for i, j, _ in trans)


def anneal_layout(labels, ops, start_order, S, iters=20000, seed=1, mode="swap"):
    """Search the initial slot order that minimises the predicted compile cost."""
    import math
    import random

    rng = random.Random(seed)
    w = len(labels)
    cur = {L: i for i, L in enumerate(sorted(labels, key=start_order))}
    def score(order):
        seq, _, _, trans = expand(labels, ops, order)
        return predicted_cost(seq, w, S) if mode == "swap" else predicted_walk_cost(trans, w, S)

    cc = score(cur)
    best = (cc, dict(cur))
    T = 0.02 * cc
    for _ in range(iters):
        a, b = rng.sample(labels, 2)
        cur[a], cur[b] = cur[b], cur[a]
        c = score(cur)
        if c < cc or rng.random() < math.exp((cc - c) / T):
            cc = c
            if c < best[0]:
                best = (c, dict(cur))
        else:
            cur[a], cur[b] = cur[b], cur[a]
        T *= 0.9995
    return best[1]


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=3)
    ap.add_argument("--spacing", type=int, default=8)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--layout", choices=["anneal", "fixed"], default="anneal",
                    help="anneal: search the slot order against the cost model; fixed: best of five simple orders")
    ap.add_argument("--mode", choices=["group", "walk", "swap"], default="group",
                    help="group: one merge per run of transpositions sharing a control bit; "
                         "walk: one merge per transposition; swap: one merge per adjacent swap")
    ap.add_argument("--depth", type=int, default=2, help="instructions allowed to merge concurrently")
    ap.add_argument("--undo", action="store_true",
                    help="undo the walk and read out two labels, as in the draft (default: read the flag directly)")
    ap.add_argument("--no-trim", action="store_true",
                    help="without undo, still transpose 0 and a first and walk n rounds")
    ap.add_argument("--sample", type=int, default=0, help="check this many random instances (0 = all)")
    args = ap.parse_args(argv)
    n = args.n
    trim = not args.undo and not args.no_trim
    labels, ops = ord_program(n, undo=args.undo, trim=trim)
    insts = list(instances(n))
    if args.undo:
        bad = [inst for inst in insts if simulate(labels, ops, inst) != (0, 0, int(truth(inst)))]
    else:
        bad = [inst for inst in insts if simulate(labels, ops, inst, trim)[2] != int(truth(inst))]
    assert not bad, f"program logic wrong on {bad[:3]}"

    best = None
    for name, key in {
        "v,d,f": lambda L: (L[0], L[1], L[2]),
        "f,v,d": lambda L: (L[2], L[0], L[1]),
        "v,f,d": lambda L: (L[0], L[2], L[1]),
        "d,f,v": lambda L: (L[1], L[2], L[0]),
        "f,d,v": lambda L: (L[2], L[1], L[0]),
    }.items():
        seq, pos, start, trans = expand(labels, ops, key)
        if best is None or len(seq) < len(best[1]):
            best = (name, seq, pos, start, trans)
    name, seq, pos, start, trans = best
    w = len(labels)
    fixed_len, fixed_cost = len(seq), predicted_cost(seq, w, args.spacing)
    if args.layout == "anneal":
        layout = anneal_layout(labels, ops, lambda L: (L[2], L[0], L[1]), args.spacing,
                               iters=20000 if n < 5 else 8000, seed=args.seed,
                               mode=args.mode)
        seq, pos, start, trans = expand(labels, ops, layout)
        name = "annealed"
        print(f"layout: {fixed_len} -> {len(seq)} swaps, predicted cost {fixed_cost} -> "
              f"{predicted_cost(seq, w, args.spacing)}", flush=True)
    print(f"n={n}: {w} labels, {len(ops)} label operations, {len(seq)} controlled adjacent swaps (order {name})", flush=True)

    t0 = time.time()
    comp = Compiler(w=w, S=args.spacing, seed=args.seed, depth=args.depth)
    if args.mode in ("walk", "group"):
        groups = []
        for i, j, c in trans:
            if args.mode == "group" and groups and groups[-1][1] == c:
                groups[-1][0].append((i, j))
            else:
                groups.append(([(i, j)], c))
        for prs, _ in groups:
            comp.controlled_group(prs)
        ctrls = [c for _, c in groups]
        print(f"{len(groups)} instructions", flush=True)
    else:
        for p, _ in seq:
            comp.controlled_swap(p)
        ctrls = [c for _, c in seq]
    comp.finish()
    if args.undo:
        k = comp.readout(pos[(0, 0, 1)], [pos[(0, 0, 0)]])
    else:
        # read the flag directly: every flag-1 slot odd, every flag-0 slot even
        k = comp.readout_split([pos[L] for L in labels if L[2] == 1], [pos[L] for L in labels if L[2] == 0])
    t1 = time.time()
    print(f"compiled: {comp.K} chunk steps, readout chunk {k}, {t1 - t0:.0f} s", flush=True)

    ok = 0
    import random

    checked = insts if not args.sample else random.Random(args.seed).sample(insts, args.sample)
    lengths = set()
    for inst in checked:
        bits = [int(ctrl_value(c, inst)) for c in ctrls]
        _, y, K = pack(comp, bits, start_label=start[(inst[1] if trim else 0, 0, 0)])
        x = seed_from_y(y, K)
        lengths.add(x.bit_length())
        ok += F(x) == int(truth(inst))
    t2 = time.time()
    res = dict(n=n, undo=args.undo, trim=trim, mode=args.mode, depth=args.depth, layout=args.layout, transpositions=len(trans), labels=w, adjacent_swaps=len(seq), seed_bits=sorted(lengths), steps_per_swap=comp.K / len(seq),
               instances=len(checked), correct=ok, compile_s=round(t1 - t0), check_s=round(t2 - t1))
    print(json.dumps(res), flush=True)
    return res


if __name__ == "__main__":
    main()
