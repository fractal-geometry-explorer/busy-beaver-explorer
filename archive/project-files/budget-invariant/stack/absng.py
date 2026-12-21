# abstract closure test: window (s0,s1 classes, first J queue classes) + tail constrained by n-grams
import random, sys, pickle
from tab import run
from canon import canon
from collections import deque, Counter, defaultdict
seed=int(sys.argv[1]); J=int(sys.argv[2]); NG=int(sys.argv[3]); SAMP=int(sys.argv[4]); src=sys.argv[5]
random.seed(seed)
def cn(x): return min(x,6)
def cr(x): return min(x,7)
def big(lo): return random.choice([lo,lo,lo+1,lo+2,lo+3,lo+5,lo+11,lo+30])
def conc_v(c,cap): return big(cap) if c==cap else c
A=pickle.load(open(src,'rb'))
# learn n-grams from full words (with end marker 8 and start marker 9)
G=set(); cont=defaultdict(set)
def grams(w):
    w=(9,)+tuple(w)+(8,)
    return [w[i:i+NG] for i in range(len(w)-NG+1)]
for a in A:
    for g in grams(a[2]): G.add(g); cont[g[:-1]].add(g[-1])
print('ngrams',len(G))
def wok(w): return all(g in G for g in grams(w))
def lev():
    k=random.random()
    n=2 if k<0.4 else 0 if k<0.55 else random.randint(3,10)
    return (n,random.choice([0,1,2,3,4,5,6,7,9,14,30]))
def absS(s,r): return (tuple((cn(n),cn(m)) for n,m in s[:2]), len(s)>2, tuple(cr(x) for x in r[:J]), len(r)>J)
def gen_tail(win):
    w=list((9,)+win)
    while True:
        ctx=tuple(w[-(NG-1):])
        if ctx not in cont: return None
        x=random.choice(sorted(cont[ctx]))
        if x==8: return w[1+len(win):]
        w.append(x)
        if len(w)>60: return None
def conc(a):
    st,more,q,qm=a
    s=[(conc_v(n,6),conc_v(m,6)) for n,m in st]
    if more: s+=[lev() for _ in range(random.randint(1,4))]
    r=list(q)
    if qm:
        t=gen_tail(q)
        if not t: return None
        r+=t
    return canon(s),[conc_v(x,7) for x in r]
seen={}; Q=deque()
for a in A:
    b=(a[0],a[1],a[2][:J],len(a[2])>J)
    if b not in seen: seen[b]=('init',None); Q.append(b)
print('init',len(seen))
halts=[]; tb=Counter(); it=0; tbex={}
while Q:
    batch=[Q.popleft() for _ in range(min(len(Q),3000))]
    cf=[]; srcs=[]
    for a in batch:
        for _ in range(SAMP):
            c=conc(a)
            if c and c[1]: cf.append(c); srcs.append(a)
    res=run(cf)
    for a,c,o in zip(srcs,cf,res):
        if o=='HALT': halts.append((a,c)); continue
        if isinstance(o,str) or not o[1]: continue
        w=tuple(cr(x) for x in o[1])
        if not wok(w):
            bad=[g for g in grams(w) if g not in G][0]; tb[bad]+=1; tbex.setdefault(bad,(a,c,o))
        b=absS(*o)
        if b not in seen: seen[b]=(a,c); Q.append(b)
    it+=1; print('iter',it,'seen',len(seen),'Q',len(Q),'halts',len(halts),'gramviol',sum(tb.values()),flush=True)
for k,v in tb.most_common(10): print('viol',v,k,tbex[k])
for h in halts[:5]: print('HALT',h)
