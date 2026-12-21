import random, sys
from gen import events
from collections import Counter
random.seed(5)
vals=[0,1,2,3,4,5,6,7,9]
B=Counter(); G=Counter(); ex={}
for _ in range(int(sys.argv[1])):
    s=[(0,0)]+[(random.choice([0,1,2,2,2,2,3,4,5,6,8]), random.choice(vals)) for _ in range(random.randint(1,5))]
    rs=[random.choice(vals) for _ in range(random.randint(0,3))]
    ev=events(s,rs,maxst=2*10**5,maxev=1)
    if not ev or ev[0][1]=='EDGE': continue
    # key: prefix of levels until first level with n!=2, plus whether rs empty / r1
    k=[]
    for (n,m) in s[1:]:
        k.append((n,m))
        if n!=2: break
    key=(tuple(k), 'rs' if rs else 'blank', min(rs[0],2) if rs else None)
    (B if ev[0][1]=='HALT' else G)[key]+=1
    if ev[0][1]=='HALT': ex[key]=(s,rs)
mixed=[k for k in B if k in G]
print('bad keys',len(B),'mixed',len(mixed))
for k in sorted(B)[:60]: print(k, B[k], G.get(k,0))
