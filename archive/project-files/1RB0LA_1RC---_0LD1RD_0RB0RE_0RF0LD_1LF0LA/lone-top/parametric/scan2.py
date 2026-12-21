# scan W = [g1, g2, T]: g1 in [a,b), g2 in [c,d)
import sys
from psim import *
a, b, c, d = [int(x) for x in sys.argv[1:5]]
S0 = first_restart(); L0 = [x[:] for x in S0.L]
for g in range(a, b):
  for g2 in range(c, d):
    S = S0.copy()
    W = [[0, g], [1, 6], [0, g2], [1, 6]] + [x[:] for x in TAIL]
    S.R = W[::-1] + S.R
    res = []
    for r in range(3):
        x = run_round(S, maxm=3*10**6)
        res.append(x[0])
        if x[0] != 'restart': break
        if S.L != L0: res.append('Ldiff'); break
    if res[-1] != 'restart': print(g, g2, res, flush=True)
print('done', flush=True)
