import random, sys
from gen import events
random.seed(int(sys.argv[2]))
def inv(s,rs): return not (s[0]==(0,0) and rs and rs[0]>=1) and all(not(rs[i]==0 and rs[i+1]==0) for i in range(len(rs)-1))
n=0; bad=[]; noev=0
for it in range(int(sys.argv[1])):
    s=[(random.randint(0,10), random.choice([0,1,2,3,4,5,6,7,8,9,11,14,20,33])) for _ in range(random.randint(1,7))]
    if random.random()<0.5: s=[(random.choice([0,2,2,1]),random.randint(0,12)) for _ in range(random.randint(1,6))]
    rs=[random.choice([0,1,2,3,4,5,6,7,9,13,30]) for _ in range(random.randint(0,5))]
    if not inv(s,rs): continue
    ev=events(s,rs,maxst=10**6,maxev=int(sys.argv[3]))
    n+=1
    if not ev: noev+=1; continue
    prev=(s,rs)
    for e in ev:
        if e[1]=='EDGE': break
        if e[1]=='HALT' or not inv(e[1],e[2]): bad.append((s,rs,prev,e)); break
        prev=(e[1],e[2])
print('runs',n,'noev',noev,'bad',len(bad))
for b in bad[:20]: print(b)
