#!/usr/bin/env python3
"""Sweep over slot forms with complete block lists (exact.py / rscan.c): PLAN.md section 10.

  python3 sweep.py --n 5 --kmax 25 --mode uniform --lo -16 --hi 16 --out results/sweep/uniform.jsonl
  python3 sweep.py --n 5 --kmax 25 --mode product --values 1,2,4 --out ...
  python3 sweep.py --n 5 --kmax 25 --mode random --lo -20 --hi 20 --count 500 --seed 1 [--gaps 1,2] --out ...
  python3 sweep.py --n 5 --kmax 25 --mode list --file forms.json --out ...      # [[b, a], ...]

For every form X_i = b_i + 3^{a_i} H it lists every block of every length k <= kmax (complete, by residue) and
writes one JSON line with the measures of section 7: ctl, gen, all, b5 (None when not reached by kmax), the number
of distinct permutations, and the number of 5-cycles and of permutations that are controlled differences by kmax.
--prefilter K P: stop after k = K unless at least P distinct permutations have appeared (the line then has
"cut": K). Runs append and skip forms already in the output file, so a run can be repeated or continued.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import random
import sys
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from exact import build, scan_k  # noqa: E402
from groups import cycle_type, differences, group_order  # noqa: E402
from ladder import Encoding  # noqa: E402


def measure(job):
    b, a, kmax, pre = job
    n = len(b)
    enc = Encoding(tuple(b), tuple(a))
    fives = {p for p in itertools.permutations(range(n)) if cycle_type(p) == (5,) + (1,) * (n - 5)}
    nall = math.factorial(n)
    perms, D = set(), set()
    res = {"n": n, "b": list(b), "a": list(a), "kmax": kmax, "ctl": None, "gen": None, "all": None, "b5": None}
    nblocks = 0
    for k in range(1, kmax + 1):
        byS = {}
        for s, _C, g in scan_k(enc, enc, k, jobs=1, parts=1):
            byS.setdefault(s, set()).add(tuple(g))
            nblocks += 1
        for P in byS.values():
            perms |= P
            if len(P) >= 2:
                if res["ctl"] is None:
                    res["ctl"] = k
                D |= differences(P)
        if res["gen"] is None and len(perms) > 1 and group_order(perms, n) == nall:
            res["gen"] = k
        if res["all"] is None and len(D) == nall:
            res["all"] = k
        if res["b5"] is None and fives and fives <= D:
            res["b5"] = k
        if pre and k == pre[0] and len(perms) < pre[1]:
            res["cut"] = k
            break
    res.update({"perms": len(perms), "diffs": len(D), "fives": len(fives & D), "blocks": nblocks})
    return res


def forms(args):
    n = args.n
    std = list(range(n))
    if args.mode == "uniform":
        return [([c] * n, std) for c in range(args.lo, args.hi + 1)]
    if args.mode == "product":
        vals = [int(v) for v in args.values.split(",")]
        return [(list(b), std) for b in itertools.product(vals, repeat=n)]
    if args.mode == "list":
        return [(list(b), list(a)) for b, a in json.load(open(args.file))]
    rng = random.Random(args.seed)
    gaps = [int(v) for v in args.gaps.split(",")]
    out = []
    for _ in range(args.count):
        b = [rng.randint(args.lo, args.hi) for _ in range(n)]
        a = [0]
        for _ in range(n - 1):
            a.append(a[-1] + rng.choice(gaps))
        out.append((b, a))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=5)
    ap.add_argument("--kmax", type=int, default=25)
    ap.add_argument("--mode", choices=["uniform", "product", "random", "list"], required=True)
    ap.add_argument("--lo", type=int, default=-16)
    ap.add_argument("--hi", type=int, default=16)
    ap.add_argument("--values", default="1,2")
    ap.add_argument("--count", type=int, default=100)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--gaps", default="1")
    ap.add_argument("--file")
    ap.add_argument("--prefilter", type=int, nargs=2, metavar=("K", "P"))
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    build()
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    have = set()
    if out.exists():
        for line in open(out):
            d = json.loads(line)
            have.add((tuple(d["b"]), tuple(d["a"])))
    todo, seen = [], set()
    for b, a in forms(args):
        key = (tuple(b), tuple(a))
        if key in have or key in seen:
            continue
        seen.add(key)
        todo.append((b, a, args.kmax, args.prefilter))
    print(f"{len(todo)} forms to scan ({len(have)} already done)", flush=True)
    with Pool(args.jobs) as pool, open(out, "a") as fh:
        for i, res in enumerate(pool.imap_unordered(measure, todo, chunksize=1)):
            fh.write(json.dumps(res) + "\n")
            fh.flush()
            if res["b5"] is not None or (i + 1) % 200 == 0:
                print(i + 1, res, flush=True)


if __name__ == "__main__":
    main()
