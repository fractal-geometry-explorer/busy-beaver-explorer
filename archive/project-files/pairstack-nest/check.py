# compare RLE sim vs naive
import sys
from rle import *
def naive(tm,N):
    T=parse(tm); tape={}; p=0;q=0
    for i in range(N):
        tr=T[(q,tape.get(p,0))]
        if tr is None: return None
        w,d,nq=tr; tape[p]=w; p+=d; q=nq
    return tape,p,q
import random
tm=sys.argv[1]
s=Sim(tm)
for k in range(2000):
    r=s.step()
    if r!=True: break
st=s.steps
tape,p,q=naive(tm,st)
# rebuild from sim
cells={}
x=s.pos-1
for a,b in reversed(s.L):
    for _ in range(b): cells[x]=a; x-=1
x=s.pos
for a,b in reversed(s.R):
    for _ in range(b): cells[x]=a; x+=1
ok = all(cells.get(k,0)==v for k,v in tape.items()) and all(tape.get(k,0)==v for k,v in cells.items()) and p==s.pos and q==s.q
print(st, ok)
