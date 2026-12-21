import sys, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/py')
import stackmap as S
def exc(w, maxst=10**6):
    pad=200; tape=[0]*pad+w+[0]*400; h=pad+len(w); q='C'; st=0; start=h; mx=h; mn=h
    while st<maxst:
        if q=='C' and st>0 and not any(tape[h:]): return st, h-start, mx-start, mn-start
        t=S.T[(q,tape[h])]
        if t is None: return 'HALT',st
        tape[h]=t[0]; h+=t[1]; q=t[2]; st+=1; mx=max(mx,h); mn=min(mn,h)
    return 'MAX',
random.seed(1)
from collections import Counter
C=Counter()
for L in range(1,22):
  for _ in range(3000):
    w=[random.randint(0,1) for _ in range(L)]
    r=exc(w)
    if r[0] in ('HALT','MAX'): print(r, w); continue
    C[(r[1],r[2])]+=1
print(sorted(C.items())[:40])
