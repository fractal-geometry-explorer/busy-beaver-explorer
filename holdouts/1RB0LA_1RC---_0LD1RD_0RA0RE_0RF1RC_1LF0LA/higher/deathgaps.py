#!/usr/bin/env python3
"""List the gap behind every staircase end E = 0^6 1^12 0^2 1^4 in a restart dump of the real run.

A walker that dies leaves E where it died; the zeros between E and the next mark are what was left of the gap it
died in.  The machine halts when that mark is 2 cells behind E (the mark was 23 cells ahead of the walker's last
counter `1 2` at its maximum; the other halting distance, 16 cells, leaves no room for E).
usage: ./sim2 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA 300000000 rx | python3 deathgaps.py
In 3*10^8 macro steps (46 s): 17 distinct gaps, the smallest 36,098, the others between 4^13.3 and 4^115.9 (and
35 distinct gaps, all at least 36,098, in the 6*10^9 macro steps of the project notes' dump).
"""
import sys, math
seen = {}
for ln, line in enumerate(sys.stdin, 1):
    if ' R: ' not in line or not line.startswith('RESTART'):
        continue
    macro = int(line.split()[1])
    runs = [(int(x[0]), int(x[2:])) for x in line.split(' R: ')[1].split() if '^' in x]
    for i in range(len(runs) - 4):
        if runs[i:i+4] == [(0, 6), (1, 12), (0, 2), (1, 4)] and runs[i+4][0] == 0:
            seen.setdefault(runs[i+4][1], macro)
for g in sorted(seen):
    print(f'gap {g if g < 10**9 else "4^%.3f" % math.log(g, 4)}  first seen at the restart of macro step {seen[g]}')
print(len(seen), 'distinct gaps behind E; smallest', min(seen) if seen else None)
