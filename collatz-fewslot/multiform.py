#!/usr/bin/env python3
"""Controlled instructions when the slot form may change at every instruction (PLAN.md section 10).

  python3 multiform.py scan --n 5 --values 1,2 --kmax 26 --out results/sweep/forms12_pairs.jsonl
  python3 multiform.py scan --file forms.json --kmax 24 --out ...     # a given list of offset vectors
  python3 multiform.py analyze results/sweep/forms12_pairs.jsonl

scan: for every ordered pair (F, F') of forms X_i = b_i + 3^i H with offsets b in values^n, the complete list of
blocks from F to F' of every length k <= kmax (by residue, exact.py), reduced to one JSON line per pair:
"diff" maps each permutation d to the least k at which two blocks F -> F' sharing a (k, s) have difference d
(sigma1^{-1} o sigma0 = d), and "first" is the least k with any block F -> F'. Appends; skips pairs already present.

analyze: K(set) is the least K such that some non-empty set S of forms is closed: from every F in S and for every
wanted difference d there is an F' in S with diff[F][F'][d] <= K. A program then compiles at K steps per
instruction at most, whatever frame and form it is in, starting from any form of S. Reported for the 5-cycles
(Barrington) and for all non-identity permutations, with the largest closed set at the least K, and the same
restricted to one form (S = {F}) for comparison.
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from exact import build, scan_k  # noqa: E402
from groups import cycle_type, differences  # noqa: E402
from ladder import Encoding  # noqa: E402


def pair(job):
    b, B, kmax = job
    n = len(b)
    src, dst = Encoding(tuple(b), tuple(range(n))), Encoding(tuple(B), tuple(range(n)))
    diff, first = {}, None
    for k in range(1, kmax + 1):
        byS = {}
        for s, _C, g in scan_k(src, dst, k, jobs=1, parts=1):
            byS.setdefault(s, set()).add(tuple(g))
        if byS and first is None:
            first = k
        for P in byS.values():
            if len(P) >= 2:
                for d in differences(P):
                    diff.setdefault("".join(map(str, d)), k)
    return {"b": list(b), "B": list(B), "kmax": kmax, "first": first, "diff": diff}


def cmd_scan(args):
    build()
    vals = [int(v) for v in args.values.split(",")]
    fs = list(itertools.product(vals, repeat=args.n))
    if args.file:
        fs = [tuple(b) for b in json.load(open(args.file))]
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    have = set()
    if out.exists():
        for line in open(out):
            d = json.loads(line)
            have.add((tuple(d["b"]), tuple(d["B"])))
    todo = [(b, B, args.kmax) for b in fs for B in fs if (b, B) not in have]
    print(len(todo), "pairs to scan", flush=True)
    with Pool(args.jobs) as pool, open(out, "a") as fh:
        for i, res in enumerate(pool.imap_unordered(pair, todo)):
            fh.write(json.dumps(res) + "\n")
            if (i + 1) % 100 == 0:
                fh.flush()
                print(i + 1, flush=True)


def closed_set(forms, diff, wanted, K, single=None):
    S = set(forms) if single is None else {single}
    while True:
        bad = {F for F in S
               if any(not any(diff.get((F, G), {}).get(d, 99) <= K for G in S) for d in wanted)}
        if not bad:
            return S
        S -= bad
        if not S:
            return S


def analyze(path):
    diff, forms, kmax = {}, set(), 0
    for line in open(path):
        d = json.loads(line)
        b, B = tuple(d["b"]), tuple(d["B"])
        forms |= {b, B}
        kmax = d["kmax"]
        diff[(b, B)] = {tuple(int(c) for c in key): k for key, k in d["diff"].items()}
    n = len(next(iter(forms)))
    ident = tuple(range(n))
    perms = [p for p in itertools.permutations(range(n)) if p != ident]
    fives = [p for p in perms if cycle_type(p) == (5,) + (1,) * (n - 5)]
    out = {"n": n, "forms": len(forms), "pairs": len(diff), "kmax": kmax}
    for name, wanted in (("five_cycles", fives), ("all_permutations", perms)):
        res = {"K": None, "closed_set": [], "single_form_K": None, "single_forms": []}
        for K in range(1, kmax + 1):
            if res["single_form_K"] is None:
                ok = [F for F in sorted(forms) if closed_set(forms, diff, wanted, K, single=F)]
                if ok:
                    res["single_form_K"], res["single_forms"] = K, ok
            if res["K"] is None:
                S = closed_set(forms, diff, wanted, K)
                if S:
                    res["K"], res["closed_set"] = K, sorted(S)
        out[name] = res
    return out


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("scan")
    s.add_argument("--n", type=int, default=5)
    s.add_argument("--values", default="1,2")
    s.add_argument("--file", help="JSON list of offset vectors, instead of --values")
    s.add_argument("--kmax", type=int, default=26)
    s.add_argument("--jobs", type=int, default=4)
    s.add_argument("--out", required=True)
    a = sub.add_parser("analyze")
    a.add_argument("file")
    args = ap.parse_args()
    if args.cmd == "scan":
        cmd_scan(args)
    else:
        print(json.dumps(analyze(args.file), indent=1))


if __name__ == "__main__":
    main()
