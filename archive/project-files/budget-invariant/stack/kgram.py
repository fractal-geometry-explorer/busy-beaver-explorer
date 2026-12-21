import pickle, random, sys
from tab import run
from canon import canon
from collections import Counter
CAP=6
def cap(x): return min(x,CAP)
R=[]
for sd in (21,22,23,24): R+=pickle.load(open(f'reach_{sd}.pkl','rb'))
firsts=Counter(); pairs=Counter(); s0s=Counter()
for s,rs in R:
    firsts[cap(rs[0])]+=1
    for i in range(len(rs)-1): pairs[(cap(rs[i]),cap(rs[i+1]),i==0)]+=1
    s0s[(min(s[0][0],4),min(s[0][1],4))]+=1
print('firsts',sorted(firsts)); print('pairs',sorted(pairs)); print('s0',sorted(s0s))
def inL(s,rs):
    if not rs: return True
    if not (s[0][1]>=3 and s[0][0]!=1): return False
    if cap(rs[0]) not in firsts: return False
    return all((cap(rs[i]),cap(rs[i+1]),i==0) in pairs for i in range(len(rs)-1))
def sample_rs():
    L=random.randint(1,6); r=[random.choice(sorted(firsts))]
    for i in range(L-1):
        opts=[b for (a,b,f) in pairs if a==cap(r[-1]) and f==(i==0)]
        if not opts: break
        r.append(random.choice(opts))
    return [x if x<CAP else random.randint(CAP,40) for x in r]
random.seed(int(sys.argv[1]))
cf=[]
for _ in range(int(sys.argv[2])):
    s=[(random.choice([0,2,2,3,4,5,6,7,9]),random.choice([0,1,2,3,4,5,6,8,12,30])) for _ in range(random.randint(1,6))]
    s=canon(s)
    rs=sample_rs()
    if inL(s,rs): cf.append((s,rs))
out=run(cf); V=[]
for c,o in zip(cf,out):
    if o=='HALT' or (isinstance(o,tuple) and not inL(*o)): V.append((c,o))
print(len(cf),'viol',len(V))
for v in V[:15]: print(v)
