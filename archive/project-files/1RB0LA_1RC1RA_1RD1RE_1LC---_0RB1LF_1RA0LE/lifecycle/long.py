# Long charge-tracked run: life-cycle statistics + interior lone-1 and danger watch.
import sys, pickle, time
from charge import *
from skel import skel
from collections import Counter
T=int(float(sys.argv[1])); out=sys.argv[2]
typ,L,C,G,R,W=init()
sdef=Counter(); lone=[]; snaps=[]; t0=time.time(); nextsnap=1e6
minL=Counter()
endk=Counter()
while W.steps<T:
    W.n+=1
    if typ=='S':
        k,_,z,_=R[-1]
        if z==0:
            k2,_,z2,_=R[-2]
            key=(min(k,4) if k%2==0 else ('o1' if k==1 else 'o'), min(k2,4) if k2%2==0 else ('o1' if k2==1 else ('o3' if k2==3 else 'o')),
                 'end' if z2 is None else z2%4, min(len(R)-2,6))
            sdef[key]+=1
            if k2<=2 and z2 is not None and len(lone)<200:
                lone.append((W.steps,key,skel(typ,L,C,G,R,cap=1000)))
    elif len(L)<2: minL[(len(L),W.n>0)]+=1
    typ=step(typ,L,C,G,R,W); W.steps+=W.cost
    if typ=='D' and C[1] is None and G[0] is None: endk[R[-1][0] if R else 0]+=0
    if W.steps>=nextsnap:
        snaps.append((W.steps,W.n,len(W.ch),len(L),len(R),skel(typ,L,C,G,R,cap=1000))); nextsnap*=1.25
W.trans_snapshot=None
pickle.dump(dict(W=W,sdef=sdef,lone=lone,snaps=snaps,minL=minL,live=list(W.ch.items())),open(out,'wb'))
print('done',W.steps,W.n,time.time()-t0)
