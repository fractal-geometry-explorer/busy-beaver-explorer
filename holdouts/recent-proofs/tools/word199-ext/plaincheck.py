"""Plain step-by-step check: tape  E> 0 1 0 W  (W given as 0/1 string), run up to N steps, report halt."""
import os, sys
W = sys.argv[1]; N = int(float(sys.argv[2]))
m = "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"
T = {}
for s, g in enumerate(m.split('_')):
    for y in (0, 1):
        x = g[3*y:3*y+3]
        T[(s, y)] = None if x == '---' else (int(x[0]), 1 if x[1] == 'R' else -1, 'ABCDEF'.index(x[2]))
from collections import defaultdict
tp = defaultdict(int)
for i, ch in enumerate('010' + W): tp[i] = int(ch)
p, st = 0, 4
for n in range(N):
    tr = T[(st, tp[p])]
    if tr is None:
        print('HALT at step', n, 'state', 'ABCDEF'[st], 'pos', p); break
    tp[p], d, st = tr; p += d
else: print('no halt in', N)
