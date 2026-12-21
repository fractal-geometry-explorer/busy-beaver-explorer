from macro import *
import sys
from collections import Counter
def cl(v,X=3):
    if v is None: return 'inf'
    return v if v<=X else 'B%d'%(v%4)
T=int(sys.argv[1])
cells=[0]*200; h=100
cells,h,kind,k=run_to_next(cells,h,0); tot=k
cfg=from_tape(cells,h,kind)
C=Counter()
while tot<T:
    typ,L,c,g,R=cfg
    key=(typ,cl(c),cl(g),tuple(cl(b) for b in L[-2:]),len(L)>=2, tuple((cl(k),cl(z)) for k,z in R[:2]))
    cells,h,kind,k2=run_to_next(cells,h,3 if typ=='D' else 2)
    nxt=from_tape(cells,h,kind); tot+=k2
    C[key]+=1
    cfg=nxt
for k,v in sorted(C.items(),key=lambda x:-x[1]): print(v,k)
