import random, sys
from tab import run
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
def bad(s,r): return len(s)>1 and s[0]==(0,0) and s[1][0]==2 and r and r[0]>=1
KG=int(sys.argv[3]) if len(sys.argv)>3 else 2
def nogap(r): return all(not all(r[i+j]==0 for j in range(KG)) for i in range(len(r)-KG+1))
def inv(s,r): return not bad(s,r) and all(x>0 for x in r[2:]) and not (len(r)>1 and r[1]==0 and r[0]<3)
def lev():
    k=random.random()
    if k<0.4: n=2
    elif k<0.6: n=0
    else: n=random.randint(1,12)
    m=random.choice([0,1,2,3,4,5,6,7,8,10,13,20,40]) if random.random()<0.8 else random.randint(0,80)
    return (n,m)
cf=[]
for _ in range(N):
    s=[lev() for _ in range(random.randint(1,9))]
    if random.random()<0.3: s=[(0,0)]+s
    r=[random.choice([0,0,1,1,2,2,3,4,5,6,9,15,40]) for _ in range(random.randint(0,7))]
    from canon import canon
    s=canon(s)
    if inv(s,r): cf.append((s,r))
res=run(cf); badl=[]
from collections import Counter
for c,o in zip(cf,res):
    if o=='HALT' or (isinstance(o,tuple) and not inv(*o)): badl.append((c,o))
print(len(cf),'viol',len(badl), Counter(o if isinstance(o,str) else 'ev' for o in res))
K=Counter()
for c,o in badl:
    K[('HALT',) if o=='HALT' else (('bad' if bad(*o) else '')+('gap' if not nogap(o[1]) else ''),)]+=1
print(K)
for b in [x for x in badl if x[1]=="HALT"][:10]+badl[:4]: print(b)
