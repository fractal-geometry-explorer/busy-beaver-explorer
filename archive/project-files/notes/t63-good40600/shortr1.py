import sys
from absgame import *
import absgame
from collections import Counter
N=float(sys.argv[1]); absgame.T=T=int(sys.argv[2]) if len(sys.argv)>2 else 8
s=Sim(); s.st=3; c=Counter(); ex={}; trip=0
while s.steps<N:
    if s.at_left(): trip+=1
    if trip>50 and len(s.L)>=3 and s.L[1][1]<T:
        rr=bruns(s)
        k=key_of(rr,'T')[1]
        shape=tuple(x if isinstance(x,str) else (x[0] if isinstance(x[0],str) else x[1]) for x in k)
        c[shape]+=1
        if shape not in ex: ex[shape]=(trip,s.steps,[n for _,n in rr[:8]], len(s.L))
    s.step()
for k,v in c.most_common(): print(v,k,ex[k])
