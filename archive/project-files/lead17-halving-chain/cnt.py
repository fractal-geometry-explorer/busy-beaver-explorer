from tok import *
import time
s=Sim(); t0=time.time()
targets=[10**k for k in range(4,12)]+[3*10**k for k in range(4,12)]
targets.sort(); i=0
while i<len(targets) and time.time()-t0<500:
    while s.steps<targets[i]: s.step()
    print(f'{s.steps:.2e} raw={s.nraw} rule={s.nrule} tokens={len(s.L)+len(s.R)} cache={len(s.cache)} t={time.time()-t0:.0f}s',flush=True); i+=1
