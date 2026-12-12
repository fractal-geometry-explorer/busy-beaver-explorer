"""Find the first lazy iteration whose configuration never appears in the raw run (within a window)."""
import sys
from lazy6 import Lazy6 as Lazy3, materialize
from visit_screen import parse
def spec(x):
    if x=='-': return None
    F,B,l=x.split(','); return (F,B,int(l))
tm,ls,rs,N=sys.argv[1],spec(sys.argv[2]),spec(sys.argv[3]),int(sys.argv[4])
K=60
z=Lazy3(tm,ls,rs); T=parse(tm); tape={}; p=0; q=0; t=0
def raw_has(snap, budget):
    global p,q,t
    for _ in range(budget):
        if p==snap[0] and q==snap[1] and tape.get(p,0)==snap[2] and tuple(tape.get(p-1-i,0) for i in range(K))==snap[3] and tuple(tape.get(p+1+i,0) for i in range(K))==snap[4]: return True
        tr=T[(q,tape.get(p,0))]; tape[p]=tr[0]; p+=tr[1]; q=tr[2]; t+=1
    return False
prev=None
for it in range(N):
    before=(z.visits[:], z.Ls.overflows, z.Rs.overflows, z.steps)
    z.run(1)
    snap=(z.pos,z.q,z.h,materialize(z.Ls,K),materialize(z.Rs,K))
    if not raw_has(snap, 2_000_000):
        print('diverged at lazy iteration',it,'raw t',t,'before',before,'after',(z.visits, z.Ls.overflows, z.Rs.overflows, z.steps))
        print('prev lazy:',prev)
        print('lazy now :', ''.join(map(str,reversed(snap[3]))), 'ABCDEF'[snap[1]], snap[2], ''.join(map(str,snap[4])))
        print('raw at t :', ''.join(str(tape.get(p-1-i,0)) for i in reversed(range(K))), 'ABCDEF'[q], tape.get(p,0), ''.join(str(tape.get(p+1+i,0)) for i in range(K)))
        break
    prev=(''.join(map(str,reversed(snap[3]))), 'ABCDEF'[snap[1]], snap[2], ''.join(map(str,snap[4])), [(''.join(map(str,c)),pp) for c,pp in z.Ls.tail][:8], [(''.join(map(str,c)),pp) for c,pp in z.Rs.tail][:8])
else: print('ok', N)
