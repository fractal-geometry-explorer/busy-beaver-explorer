"""Validate Lazy2 against a raw run: lazy configurations must appear, in order, among the raw configurations
(compared by head position, state, head cell and K cells on each side)."""
import sys, time
from lazy5 import Lazy3 as Lazy2, materialize
from visit_screen import parse
def spec(x):
    if x=='-': return None
    F,B,l=x.split(','); return (F,B,int(l))
tm,ls,rs,N,every=sys.argv[1],spec(sys.argv[2]),spec(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
K=24; maxraw=int(sys.argv[6]) if len(sys.argv)>6 else 10**8
z=Lazy2(tm,ls,rs); snaps=[]; t0=time.time()
for i in range(N):
    if z.run(every): break
    snaps.append((z.pos,z.q,z.h,materialize(z.Ls,K),materialize(z.Rs,K)))
T=parse(tm); tape={}; p=0; q=0; t=0; j=0
while j<len(snaps) and t<maxraw:
    sp=snaps[j]
    if p==sp[0] and q==sp[1] and tape.get(p,0)==sp[2]:
        if tuple(tape.get(p-1-i,0) for i in range(K))==sp[3] and tuple(tape.get(p+1+i,0) for i in range(K))==sp[4]:
            j+=1; continue
    tr=T[(q,tape.get(p,0))]
    if tr is None: break
    tape[p]=tr[0]; p+=tr[1]; q=tr[2]; t+=1
print(tm,'snapshots',len(snaps),'matched in order',j,'raw steps',t,'lazy',z.summary(),'%.1fs'%(time.time()-t0))
