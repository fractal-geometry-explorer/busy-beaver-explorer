import random, sys
from tab import run
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
def badS(s,r): return len(s)>1 and s[0]==(0,0) and s[1][0]==2 and s[1][1] in (1,3) and r and r[0]>=1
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
    if badS(s,r): continue
    cf.append((s,r))
res=run(cf); bad=[]
for c,o in zip(cf,res):
    if o=='HALT' or (isinstance(o,tuple) and badS(*o)): bad.append((c,o))
from collections import Counter
print(len(cf), 'bad',len(bad), Counter(o if isinstance(o,str) else 'ev' for o in res))
for b in bad[:10]: print(b)
