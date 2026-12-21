import random, sys
from tab import run
from canon import canon
from collections import Counter
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
def H(r):
    for i in range(1,len(r)):
        if r[i]==0:
            x=r[i-1]
            if not ((x%2==1 and x<=7) or x>=9): return False
            if x==1 and i-1>0: return False
            if i==2 and r[0]==0 and x<9: return False
            if i==2 and r[0]==3 and x<5: return False
    return True
def lev():
    k=random.random()
    n=2 if k<0.4 else 0 if k<0.55 else random.randint(3,10)
    return (n,random.choice([0,1,2,3,4,5,6,7,9,14,30]))
def bad(s,r): return s[0]==(0,0) and len(s)>1 and s[1][0]==2 and r and r[0]>=1
cf=[]
while len(cf)<N:
    s=canon([lev() for _ in range(random.randint(1,7))])
    r=[random.choice([0,0,0,1,2,3,3,4,5,6,7,8,9,20]) for _ in range(random.randint(1,7))]
    if H(r) and not bad(s,r): cf.append((s,r))
out=run(cf); V=Counter(); ex={}
for c,o in zip(cf,out):
    if o=='HALT': V['HALT']+=1; ex.setdefault('HALT',c); continue
    if isinstance(o,str): continue
    if not H(o[1]) or bad(*o):
        k=('bad' if bad(*o) else 'H', c[0][0][0]==2, tuple(min(x,7) for x in c[1][:4]))
        V[k]+=1; ex.setdefault(k,(c,o))
print(N,sum(V.values()))
for k,v in V.most_common(25): print(v,k,ex[k])
