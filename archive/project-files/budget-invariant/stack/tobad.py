import itertools, random, sys
from gen import events
def bad(s,rs): return len(s)>=2 and s[0]==(0,0) and s[1]==(2,3) and len(rs)>0
random.seed(2)
cnt=0; hits=[]; fails=0
vals=[0,1,2,3,4,5,6,7,9,12]
for _ in range(int(sys.argv[1])):
    s=[(random.choice([0,1,2,2,2,3,4,5,6,8]), random.choice(vals)) for _ in range(random.randint(1,4))]
    rs=[random.choice(vals) for _ in range(random.randint(0,3))]
    if bad(s,rs): continue
    ev=events(s,rs,maxst=2*10**5,maxev=1)
    if not ev: fails+=1; continue
    e=ev[0]
    if e[1] in ('HALT','EDGE'): hits.append((s,rs,e)); continue
    cnt+=1
    if bad(e[1],e[2]): hits.append((s,rs,e))
print('ok',cnt,'noevent',fails,'hits',len(hits))
for h in hits[:30]: print(h)
