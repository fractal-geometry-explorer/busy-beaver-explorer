import pickle, random, sys
from tab import run
from canon import canon
from collections import Counter
CAP=6
def cap(x): return min(x,CAP)
def sc(s): return (min(s[0][0],4),min(s[0][1],4))
R=[]
for sd in (21,22,23,24): R+=pickle.load(open(f'reach_{sd}.pkl','rb'))
tri=set(); pairs=set()
for s,rs in R:
    if not rs: continue
    tri.add((sc(s),cap(rs[0]),cap(rs[1]) if len(rs)>1 else 'E'))
    for i in range(1,len(rs)-1): pairs.add((cap(rs[i]),cap(rs[i+1])))
def inL(s,rs):
    if not rs: return True
    if not (s[0][1]>=3 and s[0][0]!=1): return False
    if (sc(s),cap(rs[0]),cap(rs[1]) if len(rs)>1 else 'E') not in tri: return False
    return all((cap(rs[i]),cap(rs[i+1])) in pairs for i in range(1,len(rs)-1))
def sample():
    while True:
        s=[(random.choice([0,2,2,3,4,5,6,7,9]),random.choice([0,1,2,3,4,5,6,8,12,30])) for _ in range(random.randint(1,6))]
        s=canon(s)
        if not(s[0][1]>=3 and s[0][0]!=1): continue
        opts=[t for t in tri if t[0]==sc(s)]
        if not opts: continue
        t=random.choice(opts); r=[t[1]]
        if t[2]!='E':
            r.append(t[2])
            for _ in range(random.randint(0,4)):
                o=[b for (a,b) in pairs if a==cap(r[-1])]
                if not o: break
                r.append(random.choice(o))
        r=[x if x<CAP else random.randint(CAP,40) for x in r]
        return s,r
random.seed(int(sys.argv[1]))
cf=[c for c in (sample() for _ in range(int(sys.argv[2]))) if inL(*c)]
out=run(cf); V=[]; E=0
for c,o in zip(cf,out):
    if o in('EDGE','MAX'): E+=1; continue
    if o=='HALT' or (isinstance(o,tuple) and not inL(*o)): V.append((c,o))
print(len(cf),'viol',len(V),'edge/max',E)
cnt=Counter()
for (s,r),o in V: cnt[(sc(s),tuple(cap(x) for x in r[:3]))]+=1
for k,v in cnt.most_common(20): print(v,k)
for v in V[:10]: print(v)
