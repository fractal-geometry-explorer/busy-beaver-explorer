# scan W = [g, (g2,) T] for halts within R rounds
import sys
from psim import *
lo, hi, g2 = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
S0 = first_restart(); L0 = [x[:] for x in S0.L]
for g in range(lo, hi):
    S = S0.copy()
    W = [[0, g], [1, 6]] + ([[0, int(g2)], [1, 6]] if g2 != '-' else []) + [x[:] for x in TAIL]
    S.R = W[::-1] + S.R
    res = []
    for r in range(3):
        x = run_round(S, maxm=3*10**6)
        res.append(x[0])
        if x[0] != 'restart': break
        if S.L != L0: res.append('Ldiff'); break
    if res[-1] != 'restart': print(g, res, flush=True)
