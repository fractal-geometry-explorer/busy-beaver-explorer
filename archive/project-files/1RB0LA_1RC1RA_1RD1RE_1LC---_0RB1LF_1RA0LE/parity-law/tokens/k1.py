from macro import *
import sys
from collections import Counter
T=int(sys.argv[1])
cells=[0]*200; h=100
cells,h,kind,k=run_to_next(cells,h,0); tot=k
C=Counter(); P=Counter()
while tot<T:
    typ,L,c,g,R=from_tape(cells,h,kind)
    for i,(k,z) in enumerate(R):
        if k<=2 and z is not None:
            prev=R[i-1] if i>0 else ('head',typ)
            C[(k, z if z<=4 else 'B%d'%(z%4), len(R)-1-i)]+=1
            P[(k,typ if i==0 else 'chain', prev[0] if i>0 and prev[0]<=4 else (('B%d'%(prev[0]%2)) if i>0 else c%4), prev[1] if i>0 else g)]+=1
    cells,h,kind,k=run_to_next(cells,h,3 if kind=='D' else 2); tot+=k
for k,v in sorted(C.items(),key=lambda x:-x[1])[:30]: print(v,k)
print('---prev')
for k,v in sorted(P.items(),key=lambda x:-x[1])[:30]: print(v,k)
