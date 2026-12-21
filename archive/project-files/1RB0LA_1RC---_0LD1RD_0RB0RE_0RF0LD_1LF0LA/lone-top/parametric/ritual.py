# from 0inf A> 0^M 1^6 0^20 (blank left), does the run reach L0 C> 0 | 0^12 1^6 0^6 T 0^(M-c) 1^6 ... ?
from psim import *
S0 = first_restart(); L0 = [x[:] for x in S0.L]
print('L0 =', L0, 'macro', S0.macro)
for M in list(range(40, 80)) + [100, 1000, 12345]:
    S = Sim(); S.s = 0; S.h = 0; S.R = [[0, 20], [1, 6], [0, M - 1]]
    res = None
    for i in range(5000):
        try: S.step()
        except Halt: res = 'HALT'; break
        if S.L == L0 and S.s == 2 and S.h == 0:
            res = S.R[::-1][:8]; break
    print(M, S.macro, res)
