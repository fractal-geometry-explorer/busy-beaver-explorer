import random, sys
from tab import run
from canon import canon
from collections import Counter
def lev():
    k=random.random()
    n=2 if k<0.4 else 0 if k<0.55 else random.randint(1,9)
    m=random.choice([0,0,1,2,3,4,5,6,7,9,13,30])
    return (n,m)
def gen():
    s=[lev() for _ in range(random.randint(1,7))]
    if random.random()<0.4: s=[(0,0)]+s
    r=[random.choice([0,0,0,1,1,2,2,3,4,5,7,20]) for _ in range(random.randint(1,6))]
    return canon(s),r
P=eval('lambda s,r:'+sys.argv[3])
random.seed(int(sys.argv[1]))
cf=[gen() for _ in range(int(sys.argv[2]))]
out=run(cf); hits=[]
for c,o in zip(cf,out):
    if isinstance(o,tuple) and P(*o) and not P(*c): hits.append((c,o))
print(len(cf),'hits',len(hits))
f=Counter()
for (s,r),o in hits: f[(s[0], s[1][0] if len(s)>1 else None, tuple(min(x,3) for x in r[:4]))]+=1
for k,v in f.most_common(25): print(v,k)
for h in hits[:8]: print(h)
