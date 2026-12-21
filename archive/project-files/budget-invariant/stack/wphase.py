# run wall phases from random flip starts; collect all wall events
import random, sys, pickle
from tab import run
from canon import canon
from collections import Counter
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
def lev():
    k=random.random()
    n=2 if k<0.45 else 0 if k<0.6 else random.randint(3,10)
    m=random.choice([0,1,2,3,4,5,6,7,8,9,11,14,20,33]) if random.random()<0.85 else random.randint(0,60)
    return (n,m)
cur=[]
for _ in range(N):
    s=[(0,0)]+[(2,random.choice([0,1,2,3,4,5,6,7,9,12,20]))for _ in range(random.randint(1,4))]+[lev() for _ in range(random.randint(0,6))]
    cur.append((canon(s),[]))
seen=[]; halts=[]; steps=0
active=cur
for it in range(int(sys.argv[3])):
    out=run(active); nxt=[]
    for c,o in zip(active,out):
        if o=='HALT': halts.append(c); continue
        if isinstance(o,str): continue
        if o[1]: seen.append((tuple(o[0][:4]),tuple(o[1]))); nxt.append(o)
    active=nxt
    if not active: break
print('wall events',len(seen),'halts',len(halts),'iters',it)
pickle.dump(seen,open(f'wph_{sys.argv[1]}.pkl','wb'))
z=Counter()
for s,r in seen:
    for i in range(1,len(r)):
        if r[i]==0: z[('zero at',i, r[i-1] if r[i-1]<4 else 'big', 'next0' if i+1<len(r) and r[i+1]==0 else '')]+=1
for k,v in z.most_common(30): print(v,k)
print('max len',max(len(r) for s,r in seen))
print(Counter(len(r) for s,r in seen))
