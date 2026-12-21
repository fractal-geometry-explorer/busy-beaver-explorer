# At macro points with an interior scar (lone 1, finite gap), count charges left of the leftmost scar
# (in L, head, and R before it) and the gap of the scar; record the minimum "distance" situations.
import sys
from charge import *
from collections import Counter
T=int(float(sys.argv[1]))
typ,L,C,G,R,W=init()
cnt=Counter(); ex=[]; scar_on=False
while W.steps<T:
    W.n+=1
    typ=step(typ,L,C,G,R,W); W.steps+=W.cost
    # R is stored top at end: R[-1] nearest
    if W.n%8 and not scar_on: continue
    idx=None
    for j in range(len(R)-1,-1,-1):
        k,_,z,_=R[j]
        if k==1 and z is not None: idx=j; break
    scar_on = idx is not None
    if idx is None: continue
    nL=sum(1 for b,c in L if c); nh=(1 if C[1] else 0)+(1 if G[1] else 0)
    nR=sum((1 if R[j][1] else 0)+(1 if R[j][3] else 0) for j in range(idx+1,len(R)))
    cnt[(nL,nh,nR)]+=1
    if (nL or nh or nR) and len(ex)<40: ex.append((W.steps,nL,nh,nR,R[idx][2],len(R)-1-idx))
print('steps',W.steps); print(sorted(cnt.items()))
for e in ex: print(e)
