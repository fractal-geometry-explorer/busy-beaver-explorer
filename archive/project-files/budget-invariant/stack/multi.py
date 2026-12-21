import random, sys
from gen import events
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
N=int(sys.argv[1]); halts=[]
def bad(s,rs): return len(s)>=2 and s[0]==(0,0) and s[1]==(2,3) and rs
for _ in range(N):
    s=[(random.choice([0,0,1,2,2,3,4,5,6,7]), random.randint(0,12)) for _ in range(random.randint(1,4))]
    rs=[random.randint(0,12) for _ in range(random.randint(0,4))]
    if bad(s,rs): continue
    ev=events(s,rs,maxst=3*10**5,maxev=400)
    prev=(s,rs)
    for e in ev:
        if e[1]=='EDGE': break
        if e[1]=='HALT': halts.append((s,rs,prev)); break
        prev=(e[1],e[2])
print(len(halts))
for h in halts[:25]: print(h)
