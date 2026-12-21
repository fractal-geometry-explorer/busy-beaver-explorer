#!/usr/bin/env python3
"""The per-width measures of PLAN.md section 7 from search.py output.

  python3 widths.py results/w4.jsonl ...   (files may mix widths; one table row per width and encoding)

For each width n it reports the least k (cumulative over every s and every k' <= k) at which
  ctl    some (k, s) has two different blocks: the cheapest move an input bit can switch
  gen    the blocks generate all of S_n
  all    every permutation of S_n is a difference of two blocks sharing a (k, s): any permutation branching
         program on n states compiles at this cost per instruction, whatever the frame
  b5     every 5-cycle of S_n (on any 5 of the n slots) is such a difference: any Barrington program, run on
         5 of the n slots, compiles at this cost per instruction (n >= 5)
and the largest k up to which every window was scanned completely: a value at or below it is exact, a value above
it is an upper bound, and "-" means not reached in the scanned range.
"""

from __future__ import annotations

import json
import math
import sys
from collections import defaultdict
from itertools import permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from groups import cycle_type, differences, group_order  # noqa: E402
from ladder import Encoding  # noqa: E402
from search import window_for  # noqa: E402


def measures(files):
    S = defaultdict(lambda: defaultdict(set))
    comp = defaultdict(dict)
    for f in files:
        for line in open(f):
            d = json.loads(line)
            enc = (tuple(d["b"]), tuple(d["a"]))
            key = (d["k"], d["s"])
            if "A" in d:
                enc = enc + (tuple(d["B"]), tuple(d["A"]))
            if d["type"] == "hit":
                S[enc][key].add(tuple(d["g"]))
            else:
                comp[enc][key] = comp[enc].get(key, False) or d["complete"]
    out = []
    for enc in comp:
        n = len(enc[0])
        ks = sorted({k for k, _ in comp[enc]})
        # k is exact when every s in 0..k was scanned completely or has an empty window
        src = Encoding(enc[0], enc[1])
        dst = Encoding(enc[2], enc[3]) if len(enc) > 2 else None
        exact = 0
        for k in range(1, max(ks) + 1):
            if all(comp[enc].get((k, s), False) or window_for(src, k, s, dst) is None for s in range(k + 1)):
                exact = k
            else:
                break
        fives = {p for p in permutations(range(n)) if cycle_type(p) == (5,) + (1,) * (n - 5)} if n >= 5 else set()
        nall = math.factorial(n)
        perms, D = set(), set()
        res = {"n": n, "b": enc[0], "a": enc[1], "exact_through": exact, "ctl": None, "gen": None,
               "all": None, "b5": None, "scanned_to": max(ks)}
        for k in ks:
            for (kk, s), P in S[enc].items():
                if kk != k:
                    continue
                perms |= P
                if len(P) >= 2 and res["ctl"] is None:
                    res["ctl"] = k
                D |= differences(P)
            if res["gen"] is None and perms and group_order(perms, n) == nall:
                res["gen"] = k
            if res["all"] is None and len(D) == nall:
                res["all"] = k
            if n >= 5 and res["b5"] is None and fives <= D:
                res["b5"] = k
            res.setdefault("trace", []).append((k, len(perms), len(D), len(fives & D)))
        out.append(res)
    return out


def main():
    rows = measures([a for a in sys.argv[1:] if not a.startswith("--")])
    print(" n  anchor  exact<=k  ctl  gen  all   b5   (scanned to k)")
    for r in sorted(rows, key=lambda r: (r["n"], r["b"])):
        f = lambda v: "-" if v is None else str(v)
        print(f"{r['n']:2d}  {r['b'][0]:6d}  {r['exact_through']:8d}  {f(r['ctl']):>3}  {f(r['gen']):>3}  "
              f"{f(r['all']):>3}  {f(r['b5']):>3}   ({r['scanned_to']})")
    if "--trace" in sys.argv:
        for r in rows:
            print(r["n"], r["trace"])


if __name__ == "__main__":
    main()
