from tok import *
from snap import ts
import sys, collections
N=float(sys.argv[1]); M=int(sys.argv[2])
s=Sim()
while s.steps<N: s.step()
cnt=0
while cnt<M:
    pm=s.mode; pl=[ts(t) for t in s.L[-5:]]; pr=[ts(t) for t in s.R[-6:][::-1]]; a=s.steps; s.step()
    if s.mode=='R' and pm!='R' and len(s.L)>=9:
        cnt+=1
        print(f'{a:>11} {len(s.L):5d} {pm}: {" ".join(pl):>40} | {" ".join(pr):30} -> R {" ".join(ts(t) for t in s.L[-5:]):>40} | {" ".join(ts(t) for t in s.R[-6:][::-1])}')
