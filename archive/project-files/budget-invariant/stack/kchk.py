# load queue-only 4-gram language; sample; collect bad-shape outputs and run one more event from them
import random, sys, pickle
from tab import run
from canon import canon
from collections import defaultdict, Counter
K=4; random.seed(int(sys.argv[1])); PER=int(sys.argv[2])
G=pickle.load(open('kfix0_4_3.pkl','rb')); nxt=defaultdict(set)
for g in G: nxt[g[:-1]].add(g[-1])
def cr(x): return min(x,7)
def big(lo): return random.choice([lo,lo,lo+1,lo+2,lo+3,lo+5,lo+11,lo+30])
def cv(c,cap): return big(cap) if c==cap else c
def lev():
    k=random.random()
    n=2 if k<0.4 else 0 if k<0.55 else random.randint(3,10)
    return (n,random.choice([0,1,2,3,4,5,6,7,9,14,30]))
def inL(r):
    w=('S',)*(K-1)+(('C',),)+tuple(cr(x) for x in r)+('E',)
    return all(w[i:i+K] in G for i in range(len(w)-K+1))
def sample():
    w=['S']*(K-1)
    while True:
        opts=sorted(nxt.get(tuple(w[-(K-1):]),()),key=str)
        if not opts: return None
        x=random.choice(opts); w.append(x)
        if x=='E': break
        if len(w)>50: return None
    q=w[K:-1]
    if not q: return None
    return canon([lev() for _ in range(random.randint(1,6))]),[cv(x,7) for x in q]
bad=lambda s,r: s[0]==(0,0) and len(s)>1 and s[1][0]==2 and r and r[0]>=1
cf=[c for c in (sample() for _ in range(PER)) if c and not bad(*c)]
out=run(cf); B=[(c,o) for c,o in zip(cf,out) if isinstance(o,tuple) and o[1] and bad(*o)]
print(len(cf),'bad outputs',len(B))
o2=run([o for c,o in B])
cnt=Counter(x if isinstance(x,str) else ('L' if inL(x[1]) else 'notL', 'bad' if bad(*x) else '') for x in o2)
print(cnt)
for (c,o),x in list(zip(B,o2))[:12]: print(c,'->',o,'->',x)
