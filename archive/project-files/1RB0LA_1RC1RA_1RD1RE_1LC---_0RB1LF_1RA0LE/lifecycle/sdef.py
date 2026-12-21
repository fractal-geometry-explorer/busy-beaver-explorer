import sys
from charge import *
from skel import skel
from collections import Counter
T=int(float(sys.argv[1]))
typ,L,C,G,R,W=init()
cnt=Counter(); shown=Counter()
while W.steps<T:
    W.n+=1
    if typ=='S' and R[-1][2]==0:
        k,_,z,_=R[-1]; k2,_,z2,_=R[-2]
        key=('k=%s'%('1' if k==1 else ('2' if k==2 else ('e' if k%2==0 else 'o'))),
             'k2=%s'%(k2 if k2<=3 else ('e' if k2%2==0 else 'o')), 'end' if z2 is None else 'z2=%d'%(z2%4), 'idx_from_end=%d'%min(len(R)-2,5))
        cnt[key]+=1
        if shown[key]<2:
            shown[key]+=1; print(W.steps,key,skel(typ,L,C,G,R,cap=1000))
    typ=step(typ,L,C,G,R,W); W.steps+=W.cost
for k,v in sorted(cnt.items()): print(v,k)
