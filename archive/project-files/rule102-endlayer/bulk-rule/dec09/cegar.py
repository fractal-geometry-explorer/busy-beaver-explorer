from cl import *
import random, collections, sys
MI=int(sys.argv[1]) if len(sys.argv)>1 else 3
M=FastModel(MACHINES[MI])
seen=pickle.load(open('seen3_1M.pkl' if MI==3 else 'seen1000000.pkl','rb'))
B,T=pickle.load(open('ngr3.pkl','rb'))
A=set(T)
nxt=collections.defaultdict(list)
for (a,b,c),v in T.items(): nxt[(a,b)].append((c,v))
SZ={'1':[1],'o1':[5,9,13],'o3':[3,7,11],'e2':[2,6,10],'e0':[4,8,12]}
def inst(c):
    if c in SZ: return (random.choice(SZ[c]),3)
    m,s=c.split('_'); 
    if m in 'OE': return None
    return (int(m),int(s))
tails=[t for t in seen if len(t)>=6]
def sample():
    t=random.choice(tails); i=random.randrange(0,len(t)-4)
    tgt=word(t)
    for _ in range(50):
        st=('^',random.choice([c for (a,c) in [(k[0],k[1]) for k in nxt] if a=='^']))
        w=list(st); L=random.randrange(1,12)
        ok=True
        while len(w)-1<L:
            opts=nxt.get((w[-2],w[-1]))
            if not opts: ok=False;break
            cs,ws=zip(*opts); w.append(random.choices(cs,weights=[x**0.3 for x in ws])[0])
        if not ok: continue
        full=w+tgt[i:]
        # junction trigrams up to the end-zone must be allowed
        n=len(full)
        if all(tuple(full[j:j+3]) in A for j in range(max(0,len(w)-2), n-END_K-2)):
            toks=[inst(c) for c in w[1:]]
            if None in toks: continue
            return tuple(toks)+t[i:]
    return None
def viol(u):
    w=['^']+word(u)
    return [(j,tuple(w[j:j+3])) for j in range(len(w)-END_K-2) if tuple(w[j:j+3]) not in A]
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
V=collections.Counter(); ex={}; n=0
while n<int(sys.argv[3]) if len(sys.argv)>3 else n<20000:
    t=sample()
    if t is None or viol(t): continue
    n+=1
    U=M.G(t)
    if isinstance(U,str): V['HALT']+=1; ex.setdefault('HALT',fmt(t)); continue
    for y in (0,1):
        u=split(U,y)
        for j,g in viol(u):
            V[g]+=1
            if g not in ex: ex[g]=(fmt(t),fmt(u))
print(n,'samples')
for k,v in V.most_common(40): print(v,k,ex[k])
