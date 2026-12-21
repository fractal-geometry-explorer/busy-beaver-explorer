from seg import *
import time,sys
s=SegSim(); t0=time.time()
targets=sorted([10**k for k in range(5,20)]+[3*10**k for k in range(5,20)]); i=0
lim=float(sys.argv[1])
while i<len(targets) and time.time()-t0<lim:
    while s.steps<targets[i]: s.step()
    ng=sum(1 for t in s.L+s.R if t[0]=='G')
    print(f'{s.steps:.2e} raw={s.nraw} rule={s.nrule} fast={s.nfast} items={len(s.L)+len(s.R)} segs={ng} cache={len(s.cache)} t={time.time()-t0:.0f}s',flush=True); i+=1
