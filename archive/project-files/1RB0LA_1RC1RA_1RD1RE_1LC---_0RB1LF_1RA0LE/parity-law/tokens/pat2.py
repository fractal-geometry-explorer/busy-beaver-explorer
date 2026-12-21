from macro import *
import sys
from collections import Counter
T=int(sys.argv[1])
cells=[0]*200; h=100
cells,h,kind,k=run_to_next(cells,h,0); tot=k
C=Counter(); n=0
while tot<T:
    cfg=from_tape(cells,h,kind)
    R=cfg[4]; n+=1
    for i in range(len(R)-1):
        (k1,z1),(k2,z2)=R[i],R[i+1]
        if k1%2==0 and z1==2 and k2==1: C[('even,2 then 1,z', z2 if z2 is None else z2%4, i)]+=1
    cells,h,kind,k=run_to_next(cells,h,3 if kind=='D' else 2); tot+=k
print(n, sorted(C.items(),key=str)[:40])
