"""1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF: how many cells one wall visit can cost on small tapes.

Tape: blank, a word u without 00 (first and last cell 1), a gap, a block of 40 ones, `0 1 0 1111`.  Start: B on
the gap, as right after a wall visit (rule `wallEven`).  Runs the plain machine until the head is back behind
the block and prints how many cells the block lost, for every u of up to L cells, split by how u ends
(`101`: a single 1 before the gap, as in the real run; `1`, `run`), and one example for each loss of 5 or more.

    python3 visit_loss.py [L]      (default 20: 20,000 words, 1 minute)
"""
import sys, itertools
from closure import T
from collections import Counter
N=40; worst=Counter(); ex={}
def run(u,hp,q):
    cells=list(u)+[0]+[1]*N+[0,1,0,1,1,1,1]
    off=5; t={i+off:c for i,c in enumerate(cells)}
    bs=off+len(u)+1; be=bs+N  # block [bs,be)
    p=off+hp; first=bs; steps=0
    while steps<200000:
        tr=T[q,t.get(p,0)]
        if tr is None: return 'halt',first-bs
        w,d,q=tr; t[p]=w; p+=d; steps+=1
        if p>=be+1: return 'wall',first-bs   # head passed the block to the tail
        # erosion: first cell of block region that is still inside a 1-run reaching be-1
        if p>=bs-2 and p<=first+3:
            k=be-1
            while t.get(k,0)==1 and k>=off: k-=1
            first=max(first,k+1) if k+1>first else first
            if first-bs>20: return 'eroded',first-bs
    return 'timeout',first-bs
L=int(sys.argv[1]) if len(sys.argv) > 1 else 20
w2=Counter(); ex2={}
for n in range(1,L+1):
    for u in itertools.product((0,1),repeat=n):
        if u[0]==0 or u[-1]==0: continue
        if any(u[i]==0 and u[i+1]==0 for i in range(n-1)): continue
        r,e=run(u,n,'B')
        cls='101' if u[-3:]==(1,0,1) else ('1' if u[-2:]==(0,1) else 'run')
        w2[(cls,r,e)]+=1
        if (cls,r,e) not in ex2: ex2[(cls,r,e)]=''.join(map(str,u))
print(sorted(w2.items()))
for k in sorted(ex2):
    if k[2]>=5 or k[1]!='wall': print(k,ex2[k])
