import random, sys
from gen import events
random.seed(int(sys.argv[2]))
vals=[0,1,2,3,4,5,6,7,9,12,20]
def inv(s,rs): return (not rs) or s[0]!=(0,0)
n=0; out=[]
for _ in range(int(sys.argv[1])):
    s=[(random.choice([0,0,1,2,2,2,3,4,5,6,8]), random.choice(vals)) for _ in range(random.randint(1,5))]
    rs=[random.choice(vals) for _ in range(random.randint(0,3))]
    if not inv(s,rs): continue
    ev=events(s,rs,maxst=3*10**5,maxev=1)
    if not ev: out.append(('noev',s,rs)); continue
    e=ev[0]
    if e[1]=='EDGE': continue
    n+=1
    if e[1]=='HALT' or not inv(e[1],e[2]): out.append((s,rs,e))
print('tested',n,'violations',len(out))
for o in out[:30]: print(o)
