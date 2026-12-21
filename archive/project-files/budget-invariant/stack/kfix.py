# k-testable invariant fixpoint: words = (ctx, queue classes...), ctx = (s0 cls, s1 cls)
import random, sys, pickle
from tab import run
from canon import canon
from collections import defaultdict, Counter
seed=int(sys.argv[1]); K=int(sys.argv[2]); ROUNDS=int(sys.argv[3]); PER=int(sys.argv[4])
random.seed(seed)
def cn(x): return min(x,6)
def cr(x): return min(x,7)
def big(lo): return random.choice([lo,lo,lo+1,lo+2,lo+3,lo+5,lo+11,lo+30])
def cv(c,cap): return big(cap) if c==cap else c
def lev():
    k=random.random()
    n=2 if k<0.4 else 0 if k<0.55 else random.randint(3,10)
    return (n,random.choice([0,1,2,3,4,5,6,7,9,14,30]))
def word(s,r):
    ctx=('C',(cn(s[0][0]),cn(s[0][1])),(cn(s[1][0]),cn(s[1][1])) if len(s)>1 else None)
    return (ctx,)+tuple(cr(x) for x in r)+('E',)
def grams(w):
    w=('S','S')[:K-1]+w if False else (('S',)*(K-1))+w
    return [w[i:i+K] for i in range(len(w)-K+1)]
G=set(); nxt=defaultdict(set)
def add(w):
    new=0
    for g in grams(w):
        if g not in G: G.add(g); nxt[g[:-1]].add(g[-1]); new+=1
    return new
A=pickle.load(open('abs_6.pkl','rb'))
for a in A:
    st=a[0]; ctx=('C',st[0],st[1] if len(st)>1 else None)
    add((ctx,)+a[2]+('E',))
if len(sys.argv)>5:
    for g in pickle.load(open(sys.argv[5],'rb')):
        if g not in G: G.add(g); nxt[g[:-1]].add(g[-1])
print('init grams',len(G))
def sample():
    w=['S']*(K-1)
    while True:
        ctx=tuple(w[-(K-1):])
        opts=sorted(nxt.get(ctx,()),key=str)
        if not opts: return None
        x=random.choice(opts); w.append(x)
        if x=='E': break
        if len(w)>K+40: return None
    w=w[K-1:]
    c=w[0]; q=w[1:-1]
    if not q: return None
    s=[(cv(c[1][0],6),cv(c[1][1],6))]
    if c[2] is not None: s.append((cv(c[2][0],6),cv(c[2][1],6))); s+=[lev() for _ in range(random.randint(0,4))]
    return canon(s),[cv(x,7) for x in q]
bad=lambda s,r: s[0]==(0,0) and len(s)>1 and s[1][0]==2 and r and r[0]>=1
for rd in range(ROUNDS):
    cf=[c for c in (sample() for _ in range(PER)) if c]
    # discard samples whose canonical form changed the ctx (aliasing)
    out=run(cf); new=0; halts=[]; nb=0
    for c,o in zip(cf,out):
        if o=='HALT': halts.append(c); continue
        if isinstance(o,str) or not o[1]: continue
        if bad(*o): nb+=1
        new+=add(word(*o))
    print('round',rd,'samples',len(cf),'grams',len(G),'new',new,'halts',len(halts),'badshape',nb,flush=True)
    for h in halts[:3]: print('  HALT',h)
    pickle.dump(G,open(f'kfix_{K}_{seed}.pkl','wb'))
    if halts: break
pass
