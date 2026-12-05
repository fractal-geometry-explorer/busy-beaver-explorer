#!/usr/bin/env python3
"""How much each end of the tape grows per visit, and whether that growth is quantized.

usage: endgrowth.py SNAPFILE

SNAPFILE is the output of tools/c/turnsnap.c.  For each side, the growth of that end between consecutive visits to it
is listed (the first quarter of the run is skipped).  If every growth is a multiple of some P > 1, the end grows by
whole copies of a period-P background word, so the visit appends a count n = growth / P of background periods; the
script prints those counts and how often n -> n' is not a function (conflicts).
"""
import sys
import math
from collections import Counter, defaultdict


def main():
    rows = [l.split() for l in open(sys.argv[1]) if len(l.split()) >= 6]
    for side in (0, 1):
        rs = [r for r in rows if int(r[1]) == side]
        ex = [int(rs[i][2 + side]) - int(rs[i - 1][2 + side]) for i in range(1, len(rs))]
        ex = ex[len(ex) // 4:]
        if not ex:
            continue
        g = 0
        for x in ex:
            g = math.gcd(g, x)
        c = Counter(ex)
        print(f"side {'LR'[side]}: {len(ex)} visits, growth {min(ex)}..{max(ex)}, {len(c)} distinct, "
              f"all multiples of {g}; most common {c.most_common(4)}")
        if g > 1:
            n = [e // g for e in ex]
            f = defaultdict(set)
            for a, b in zip(n, n[1:]):
                f[a].add(b)
            conf = sum(len(v) > 1 for v in f.values())
            print(f"  periods appended: {' '.join(map(str, n[-40:]))}")
            print(f"  n -> next n: {len(f)} values of n, {conf} with more than one successor")


if __name__ == '__main__':
    main()
