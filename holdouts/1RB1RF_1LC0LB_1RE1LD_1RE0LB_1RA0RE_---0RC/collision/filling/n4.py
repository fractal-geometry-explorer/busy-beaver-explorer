# raw sends from the 9 phases of the 3-word end counter at flip 016; random visit counts per epoch
from n2 import *
import time
ws=[64543873016+i for i in range(8)]
U.update({w:us(w) for w in ws})
def run(seed,lo,hi,m=80):
    random.seed(seed); i=random.randrange(9)
    t=b12(pk[i])+row*m+[1]; path=[i]
    for w in ws:
        C,u=U[w]
        for _ in range(C):
            s,t,k=rs('A',t)
            if s not in 'BD': return ('haltA',w,path)
        t=list(dig(u,R))+t
        n=random.randrange(lo,hi)
        for j in range(n):
            s,t,k=rs('E',t)
            if s not in 'BD': return ('haltE',w,path)
        t=list(strip(tuple(t))); path.append(' '.join(words(t).split(' ')[:3]))
    return ('ok',path)
lo,hi,seed0=map(int,sys.argv[1:4]);c=collections.Counter();T0=time.time();ex=[]
sd=seed0
while time.time()-T0<int(sys.argv[4]):
    r=run(sd,lo,hi); sd+=1000
    c[r[:2] if r[0]!='ok' else 'ok']+=1
    if r[0]!='ok' and len(ex)<3: ex.append(r)
print(sys.argv[1:],sum(c.values()),c);[print(e) for e in ex]
