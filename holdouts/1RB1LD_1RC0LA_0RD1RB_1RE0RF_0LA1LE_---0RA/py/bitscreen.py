"""Is the one-block correction of the halving map a function of simple local features? (15 December 2026)

usage: python3 holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/bitscreen.py

For each pair of consecutive phase changes in data/phases.jsonl and each level j at least three below the top,
e = floor(c_j / 2) - c'_(j+1) is 0 or 1. The script tries every choice of up to three features (the level's count
mod 2 and mod 4, the reservoir mod 2 and mod 4, the neighbouring levels mod 2 and mod 4, the new neighbours' parity,
the correction of the level below, whether j = 1) and of the short blocks before or after the level, and prints
the fewest conflicts found (a conflict: same features, different e).
"""
import collections
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phasemap import levels, to_blocks  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    rows = []
    for line in open(os.path.join(HERE, '..', 'data', 'phases.jsonl')):
        d = json.loads(line)
        lv, _ = levels(to_blocks(d['tape']))
        first = {}
        for i, (j, c, jk) in enumerate(lv):
            if j not in first:
                first[j] = (c, jk[:-1], lv[i + 1][2][:-1] if i + 1 < len(lv) else ())
        rows.append((d['t'], first))
    samples = []
    for (t0, a), (t1, b) in zip(rows, rows[1:]):
        if t0 < 3e6:
            continue
        top = max(a)
        for j in a:
            if j >= 1 and a[j][0] >= 2 and j + 1 in b and top - j >= 3:
                c = a[j][0]
                g = lambda k: a[k][0] if k in a else 0
                f = {'p': c % 2, 'm4': c % 4, 'p0': g(0) % 2, 'q0': g(0) % 4, 'pm': g(j - 1) % 2, 'pp': g(j + 1) % 2,
                     'mm4': g(j - 1) % 4, 'pp4': g(j + 1) % 4, 'Bp': b[j][0] % 2 if j in b else -1,
                     'Bpp': b[j + 2][0] % 2 if j + 2 in b else -1,
                     'eb': g(j - 1) // 2 - b[j][0] if j >= 2 and j in b else -1, 'j1': int(j == 1),
                     'before': a[j][1], 'after': a[j][2]}
                samples.append((f, c // 2 - b[j + 1][0]))
    best = []
    for r in (1, 2, 3):
        for ks in itertools.combinations(samples[0][0], r):
            seen, bad = {}, 0
            for f, e in samples:
                k = tuple(f[x] for x in ks)
                if k in seen and seen[k] != e:
                    bad += 1
                seen.setdefault(k, e)
            best.append((bad, len(seen), ks))
    best.sort()
    print(f"{len(samples)} comparisons; e counts {dict(collections.Counter(e for _, e in samples))}")
    for bad, n, ks in best[:8]:
        print(f"  {bad:3d} conflicts with {n:3d} classes: {', '.join(ks)}")


if __name__ == '__main__':
    main()
