from macro import *
import sys
from collections import Counter
def cl(v,X=5):
    if v is None: return 'inf'
    return v if v<=X else 'B%d'%(v%4)
T=int(sys.argv[1])
cells=[0]*200; h=100
cells,h,kind,k=run_to_next(cells,h,0); tot=k
cfg=from_tape(cells,h,kind)
C=Counter(); H=Counter(); seen=0
while tot<T:
    typ,L,c,g,R=cfg
    seen+=1
    if seen%7==0:
        for i,(k,z) in enumerate(R):
            if z is not None and z%4==0:
                nxt=R[i+1] if i+1<len(R) else None
                C[(cl(k),cl(z),cl(nxt[0]) if nxt else '-',cl(nxt[1]) if nxt else '-')]+=1
        if typ=='D' and g is not None and g%4==1:
            H[('D',cl(c),cl(g),cl(R[0][0]) if R else '-',cl(R[0][1]) if R else '-', tuple(cl(b) for b in L[-2:]))]+=1
    cells,h,kind,k2=run_to_next(cells,h,3 if typ=='D' else 2)
    cfg=from_tape(cells,h,kind); tot+=k2
print('dl chains (k,z,k2,z2):')
for k,v in sorted(C.items(),key=lambda x:-x[1]): print(' ',v,k)
print('D heads with g=1 mod 4 (c,g,k2,z2,L-2):')
for k,v in sorted(H.items(),key=lambda x:-x[1]): print(' ',v,k)
