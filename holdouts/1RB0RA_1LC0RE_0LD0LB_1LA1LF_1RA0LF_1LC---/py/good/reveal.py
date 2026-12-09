import os
import sys
from absgame import *
import absgame
N=float(sys.argv[1]); absgame.T=T=int(sys.argv[2]) if len(sys.argv)>2 else 8
s=Sim(); s.st=3; trip=0; done=True; n=0
from collections import Counter
c=Counter()
while s.steps<N:
    if s.at_left(): trip+=1; done=False
    if not done and trip>50 and len(s.L)>=3 and s.L[1][1]<T:
        rr=bruns(s)
        if rr[1][1]<T and s.pos-s.lo>=rr[0][1]+rr[1][1]+4:
            done=True; n+=1
            k=key_of(rr,'T')[1]
            prel=s.pos-s.lo-rr[0][1]
            line=(trip,s.steps,'ABCDEF'[s.st],s.h,'prel',prel,k,[n for _,n in rr[:7]])
            c[(k,'ABCDEF'[s.st],s.h,prel if prel<20 else 'far')]+=1
            if n<=60: print(*line,flush=True)
    if not s.step(): print('HALT'); break
print('reveals',n)
for k,v in c.most_common(): print(v,k)
