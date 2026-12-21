"""Learned n-gram closure (untagged, coarse sizes), recording where each new gram came from."""
import sys, os, pickle, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, regular, split, END
N=int(sys.argv[1]); ROUNDS=int(sys.argv[2]); SAMP=int(sys.argv[3]); TARGET=eval(sys.argv[4]) if len(sys.argv)>4 else None
M=FastModel(MACHINES[0]); rng=random.Random(7)
def ab(x):
    m,s=x
    if s==3: return 'o1' if m==1 else ('O'+str(m%4) if m%2 else 'E'+str(m%4))
    return (m,s)
def conc(a):
    if isinstance(a,tuple): return a
    if a=='o1': return (1,3)
    r=int(a[1]); v={'O1':5,'O3':3,'E0':4,'E2':2}[a]
    return (v+4*rng.choice([0,0,1,2,5]),3)
def grams(t):
    tt=['^']*(N-1)+[ab(x) for x in t]
    return {tuple(tt[i:i+N]) for i in range(len(tt)-N+1)}
seen=pickle.load(open('seen300k.pkl','rb'))
Gs=set(); src={}
for t in seen: Gs|=grams(t)
for g in Gs: src[g]=('bfs',)
print('initial',len(Gs))
for r in range(ROUNDS):
    succ=collections.defaultdict(list)
    for g in Gs: succ[g[:-1]].append(g[-1])
    new={}; halts=[]
    for _ in range(SAMP):
        ctx=('^',)*(N-1); w=[]
        for _ in range(40):
            nx=succ.get(ctx)
            if not nx: break
            a=rng.choice(nx); w.append(a); ctx=ctx[1:]+(a,)
            if isinstance(a,tuple) and a[1]==END: break
        else: continue
        if not w or not isinstance(w[-1],tuple) or w[-1][1]!=END: continue
        t=tuple(conc(a) for a in w); U=M.G(t)
        if isinstance(U,str):
            if U=='HALT': halts.append(fmt(t))
            continue
        for y in (0,1):
            for g in grams(split(U,y))-Gs:
                if g not in new: new[g]=(fmt(t),fmt(U),y)
    print('round',r,'new',len(new),'halts',len(halts),halts[:2],flush=True)
    for g,v in new.items():
        src[g]=v
        if TARGET and all(any(x==y for x in g) for y in TARGET): print('   TARGET',g,v)
    Gs|=set(new)
    if not new: break
pickle.dump((Gs,src),open(f'bigram_N{N}.pkl','wb'))
