#!/usr/bin/env python3
"""Cut the tick log of c/ticks.c into stretches where the cells before the tail repeat with a fixed period.

    gcc -O2 -o /tmp/ticks c/ticks.c && /tmp/ticks 30000000000 > /tmp/ticks.txt
    python3 py/regimes.py /tmp/ticks.txt

Prints one line per stretch of at least 150 ticks: first tick, period, length, length of the irregular
stretch that follows, and the ratio of the total to the previous total.
"""
import sys
import numpy as np

rows = [l.split() for l in open(sys.argv[1]) if not l.startswith('HALT')]
ids = {}
a = np.array([ids.setdefault(r[4][-16:], len(ids)) for r in rows])
n = len(a)
idx = np.arange(n)
per = np.zeros(n, int)
for p in range(90, 0, -1):
    eq = np.zeros(n, bool)
    eq[p:] = a[p:] == a[:-p]
    run = idx - np.maximum.accumulate(np.where(~eq, idx, -1))
    per[run >= 2 * p] = p            # the smallest period that has held for two rounds
out, i = [], 0
while i < n:
    j = i
    while j < n and per[j] == per[i]:
        j += 1
    if per[i] > 0 and j - i >= 150:
        out.append([i, int(per[i]), j - i, 0])
    elif out:
        out[-1][3] += j - i
    i = j
print(f'{n} ticks, {len(ids)} different boundary words, {len(out)} stretches')
prev = None
for i, p, ln, gap in out:
    ratio = f'{(ln + gap) / prev:.3f}' if prev else ''
    print(f'tick {i:7d}  period {p:2d}  length {ln:5d}  then irregular {gap:3d}  ratio {ratio}')
    prev = ln + gap
