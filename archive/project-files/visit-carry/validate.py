"""Compare lazy and raw runs by the sequence of left-record events (new leftmost cell: state and the 40 cells left of head)."""
import sys
from lazy import Lazy, mirror, materialize
from visit_screen import parse
tm,F,B,side,l,N=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4],int(sys.argv[5]),int(sys.argv[6])
import time; T0=time.time()
z=Lazy(tm,F,B,side,l)
ev=[]; minl=0
while len(ev)<N:
    r=z.run(1)
    if r: print('lazy halt'); break
    if len(z.L)<1 and (not ev or True):
        pass
    pos=z.pos
    if pos<minl: minl=pos; ev.append((z.q, materialize(z,40)))
# raw
T=parse(mirror(tm) if side=='L' else tm); tape={}; p=0; q=0; minr=0; rv=[]; t=0
while len(rv)<N:
    tr=T[(q,tape.get(p,0))]
    if tr is None: print('raw halt'); break
    tape[p]=tr[0]; p+=tr[1]; q=tr[2]; t+=1
    if p<minr: minr=p; rv.append((q, tuple(tape.get(p+i,0) for i in range(40))))
same=sum(1 for a,b in zip(ev,rv) if a==b)
print('events',len(ev),len(rv),'state-match',same, 'raw steps',t,'lazy',z.summary())
print("time",time.time()-T0)
