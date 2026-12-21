import random, sys
from evf import T, cellsR, parse, S
from collections import Counter, defaultdict
def Fx(q,t,l,bl,fuel=10**6,pad=200):
    R=cellsR(l,bl); left=[1,0]+[1]*(t-1); tape=left+R+[0]*pad
    pos=len(left); mx=pos; n=0
    while n<fuel:
        a=tape[pos]; tr=T[(q,a)]
        if tr is None: return 'HALT',mx-len(left)
        tape[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1; mx=max(mx,pos)
        if pos>=len(tape)-1: return 'RIGHT',mx
        if pos==0: return (S[q],)+parse(tape[0:])[:1], mx-len(left)
    return 'FUEL',0
def blk_of(l,bl,off):
    # which block index does cell offset off (from R start) fall in: -1 = the l-run
    if off<l: return -1
    off-=l; 
    for i,b in enumerate(bl):
        if off<b+1: return i
        off-=b+1
    return len(bl)+off  # beyond end
rnd=random.Random(1)
stat=defaultdict(Counter)
for q in range(6):
  for t in (1,2):
    for l in range(1,14):
      for it in range(300):
        bl=[rnd.randint(0,8) for _ in range(rnd.randint(0,7))]
        r,mx=Fx(q,t,l,bl)
        k=blk_of(l,bl,mx) if r not in ('RIGHT','FUEL') else 99
        stat[(S[q],t,l)][min(k,9)]+=1
for key,c in stat.items():
    if max(c)>=1: print(key, sorted(c.items()))
