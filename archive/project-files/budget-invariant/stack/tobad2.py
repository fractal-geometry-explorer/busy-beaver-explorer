import random, sys
from gen import events
def first(s,rs):
    ev=events(s,rs,maxst=2*10**5,maxev=1)
    return ev[0] if ev else None
random.seed(int(sys.argv[2]))
vals=[0,1,2,3,4,5,6,7,9,12]
n=0; hits=[]
for _ in range(int(sys.argv[1])):
    s=[(random.choice([0,1,2,2,2,3,4,5,6,8]), random.choice(vals)) for _ in range(random.randint(1,5))]
    rs=[random.choice(vals) for _ in range(random.randint(0,3))]
    e=first(s,rs)
    if e is None or e[1] in ('HALT','EDGE'): continue
    n+=1
    e2=first(e[1],e[2])
    if e2 is not None and e2[1]=='HALT': hits.append((s,rs,e[1],e[2]))
print('nonbad',n,'to bad',len(hits))
for h in hits[:20]: print(h)
