from seg import *
from tok import direct
import sys
def norm(x,hp):
    i=0
    while i<len(x) and x[i]=='0' and i<hp: i+=1
    return x[i:].rstrip('0'), hp-i
for N in map(float,sys.argv[1:]):
    s=SegSim()
    while s.steps<N: s.step()
    tape,h,q=full(s)
    t,p,qq=direct(s.steps)
    lo=min(min(t),p); hi=max(max(t),p)
    ds=''.join(str(t.get(i,0)) for i in range(lo,hi+1))
    A=norm(tape,h); B=norm(ds,p-lo)
    print(N, s.steps, A==B and q==qq, s.nraw, s.nrule, s.nfast)
