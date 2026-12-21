from tok import *
from snap import rle, ts
import sys
N=float(sys.argv[1]); M=int(sys.argv[2]); KL=int(sys.argv[3]); KR=int(sys.argv[4])
s=Sim()
while s.steps<N: s.step()
cnt=0; last=None
while cnt<M:
    pm=s.mode; s.step()
    if s.mode=='R' and pm!='R' and len(s.L)<=KL+3:
        cnt+=1
        Ls=rle([ts(t) for t in s.L]); Rt=[ts(t) for t in s.R[::-1]]
        # first marker index
        fm=next((i for i,t in enumerate(Rt) if t[0]!='D'),None)
        print(f'{s.steps:>11} {Ls:>40} || {" ".join(Rt[:KR])} ... [{fm}] {" ".join(Rt[fm-2:fm+6]) if fm is not None else ""} ... {" ".join(Rt[-6:])}')
