from psim import *
import time
t=time.time()
S=first_restart()
print('first restart macro',S.macro,'L',S.L[-12:],'R',S.R[::-1][:12],'s',S.s,'h',S.h, time.time()-t)
L0=[x[:] for x in S.L]
for r in range(4):
    res=run_round(S)
    print(res, S.L==L0, parseW(S.R[::-1])[1], [len(p) for p in (parseW(S.R[::-1])[0] or [])], time.time()-t)
