#!/usr/bin/env python3
"""Check hyb.back (the merged counter's return to the restart) against the jump simulator on synthetic tapes.

Build first:  g++ -O2 -o sim2 ../sim2.cpp && gcc -O2 -o p3rem p3rem.c
For top digit 1 and 2, n = 3..40 digits, several walls W and one or three trail blocks, the simulator's restart
from  X 1^W 0 [top 2^n 1] 01 C> 0^inf  must equal  0^(k1-26) 1^6, 0^(k-2) 1^6 per later block, 0^G REM(n)
with G = W+3n+6 (top 2) or W + 2*4^(n+1) + 3n+7 (top 1); REM(n) comes from the plain simulation p3rem.c."""
import sys
from h import *
import hyb
from hyb import RL, runs_of, norm, P0
bad = 0; cases = 0
for tp in '21':
    for n in range(3, 41):
        for W, ks in ((10**6 + n % 4, [1322]), (777 + 5 * n, [1322, 8630, 137382806])):
            if n > 12 and len(ks) == 1 and n % 3: continue
            X = [list(q) for q in P0]
            for k in ks: X += [[1, k], [0, 1], [1, 2], [0, 1]]
            tail = runs_of('0' + RL[tp] + RL['2'] * n + RL['1'] + '01')
            last = sim('0^1', 10**9, 'Px1r', L=fmt(norm(X + [[1, W]] + tail)))[-1]
            g = parse(last.split(' R: ')[1]); g[0][1] += 1
            ok = hyb.back(X, W, tp, n) == g; bad += not ok; cases += 1
            if not ok: print('MISMATCH tp', tp, 'n', n, 'W', W, 'blocks', len(ks))
print(cases, 'cases', 'ALL MATCH' if not bad else '%d BAD' % bad); sys.exit(1 if bad else 0)
