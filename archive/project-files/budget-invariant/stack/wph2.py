import random, sys
from tab import run
from canon import canon
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
def lev():
    k=random.random()
    n=2 if k<0.45 else 0 if k<0.6 else random.randint(3,10)
    m=random.choice([0,1,2,3,4,5,6,7,8,9,11,14,20,33]) if random.random()<0.85 else random.randint(0,60)
    return (n,m)
starts=[]
for _ in range(N):
    s=[(0,0)]+[(2,random.choice([0,1,2,3,4,5,6,7,9,12,20]))for _ in range(random.randint(1,4))]+[lev() for _ in range(random.randint(0,6))]
    starts.append(canon(s))
P=eval('lambda s,r:'+sys.argv[3])
active=[(i,(s,[])) for i,s in enumerate(starts)]; hist={i:[] for i in range(N)}; shown=0
for it in range(60):
    out=run([c for i,c in active]); nxt=[]
    for (i,c),o in zip(active,out):
        if isinstance(o,str): continue
        hist[i].append(o)
        if o[1]:
            if P(*o) and shown<int(sys.argv[4]):
                shown+=1; print(starts[i]); [print('   ',h[0][:5],h[1]) for h in hist[i]]
                continue
            nxt.append((i,o))
    active=nxt
