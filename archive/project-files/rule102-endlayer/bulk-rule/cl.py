import sys, random, collections, pickle
from g import *
K=int(sys.argv[1]); NS=int(sys.argv[2]); seed=int(sys.argv[3]) if len(sys.argv)>3 else 1
seen=pickle.load(open('bfs300000.pkl','rb'))
R=random.Random(seed)
zones=list({t[-K:] for t in seen if len(t)>=K})
shorts=[t for t in seen if len(t)<K]
def ev(x): return x[1]==3 and x[0]%2==0
def viol(w):
    """violations of C inside the interior word w (the tokens before the last K, plus junction to next token)"""
    for i,x in enumerate(w):
        if not (regular(x) or ev(x) or x in ((3,0),(3,2))): return 'tok '+fmt((x,))
    for i in range(len(w)-1):
        a,b=w[i],w[i+1]
        if a==(3,0) and not ev(b): return 'T then '+fmt((b,))
        if a==(3,2) and not regular(b): return 'S then '+fmt((b,))
        if b==(3,2) and a!=(1,3): return fmt((a,))+' then S'
    for i in range(len(w)-2):
        if ev(w[i]) and ev(w[i+1]) and ev(w[i+2]): return 'eee'
    return None
def rand_interior(n):
    w=[]
    while len(w)<n:
        r=R.random()
        if r<.55: w.append((R.choice([1,1,1,3,3,5,7,9,11,13]),3))
        elif r<.75: w.append((R.choice([2,4,6,8,10,12]),3))
        elif r<.88: w.append((3,0)); w.append((R.choice([2,4,6,8,10]),3))
        else: w.append((1,3)); w.append((3,2)); w.append((R.choice([1,3,5,7,9]),3))
    return tuple(w[:n])
stats=collections.Counter(); ex={}
newz=collections.Counter()
for _ in range(NS):
    n=R.randrange(0,16)
    w=rand_interior(n); z=R.choice(zones)
    t=w+z
    if viol(t[:-K+1] if K>1 else t): continue
    U=M.G(t)
    if isinstance(U,str):
        stats['G:'+U]+=1; ex.setdefault('G:'+U,fmt(t)); continue
    for y in (0,1):
        u=split(U,y)
        if len(u)<K: stats['short']+=1; continue
        v=viol(u[:-K+1])
        if v: stats[v]+=1; ex.setdefault(v,fmt(t)+'  ->  '+fmt(u))
        else:
            stats['ok']+=1
            if u[-K:] not in zones: newz[u[-K:]]+=1
print(stats)
for k,v in ex.items(): print(k,'::',v)
print('new zones',len(newz))
