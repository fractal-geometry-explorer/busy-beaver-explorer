# Statistics of the clean prefix and of block births at the frontier (README, "Block weights").  usage: frontier_stats.py NVISITS
import sys,collections
from pairmodel import *
from visits import pairs,nextvisit
N=int(sys.argv[1])
cur=[0]+[1]*11+[0,0]+[1]*3
for v in range(4,60): cur=nextvisit(cur)
P=[list(x) for x in pairs(cur[1:])]; v=60
H=collections.Counter();HL=collections.Counter();HB=collections.Counter();Hd=collections.Counter()
mins=[]
while v<N:
    Lc=clean_len(P); w1=1+(P[0][0]-1)/6
    P2,T,deep=visit_step(P)
    L2=clean_len(P2)
    # blocks at new positions >= Lc (old positions > Lc) are births  (old clean blocks 2..Lc -> new 1..Lc-1)
    births=[(j+1)+(P2[2*j][0]-1)/6 for j in range(max(Lc-1,0),L2)]
    # were old clean blocks all preserved?  (a carrier that did not reach them leaves them; check shift law)
    for j in range(1,Lc):
        d=P2[2*(j-1)][0]-P[2*j][0] if j-1<L2 else None
        Hd[d if d is None or d<=8 else 99]+=1
    HL[min(max(T-3*(Lc-1),-12),30)]+=1
    H[L2-Lc]+=1
    for b in births: HB[round(b-w1)]+=1
    mins.append((v,min(births)-w1 if births else None))
    P=P2;v+=1
print('Lc change',sorted(H.items()))
print('leftover trips',sorted(HL.items()))
print('birth w - w1',sorted(HB.items()))
print('old-block increments',sorted(Hd.items(),key=str))
