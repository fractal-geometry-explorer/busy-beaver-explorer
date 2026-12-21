from tok import *
from snap import ts
import sys, collections
N=float(sys.argv[1]); N2=float(sys.argv[2])
s=Sim()
while s.steps<N: s.step()
c=collections.Counter(); st=collections.Counter(); s0=s.steps
while s.steps<N2:
    pm=s.mode; a=s.steps; s.step()
    if s.mode=='R' and pm!='R':
        # classify by left shape
        if len(s.L)==2 and s.L[0][0]=='b' and set(s.L[0][1])=={'1'} and s.L[1][0]=='S': k='timer'
        else: k='other%d'%min(len(s.L),9)
        c[k]+=1
print(s0, s.steps, dict(sorted(c.items())))
