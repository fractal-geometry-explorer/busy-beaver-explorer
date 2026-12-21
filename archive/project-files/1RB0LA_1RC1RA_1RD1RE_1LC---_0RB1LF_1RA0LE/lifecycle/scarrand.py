import random, sys
from sym import step, Halt, Odd
from scar import viol
from collections import Counter
def good(cfg):
    typ,L,c,g,R=cfg
    if any(b%2 for b in L): return False
    if any(z is not None and z%2 for k,z in R): return False
    if typ=='S' and c%2==0: return False
    if typ=='D' and g is not None and g%2==0: return False
    return True
def danger(cfg):
    typ,L,c,g,R=cfg
    return typ=='S' and len(R)>1 and R[0][1]==0 and R[0][0]>=2 and R[1][0]==1 and R[1][1] is not None
def gen():
    typ=random.choice('DS')
    L=[random.choice([2,2,6,10,4,8,12]) for _ in range(random.randint(0,4))]
    R=[]
    for _ in range(random.randint(1,5)):
        R.append((random.choice([1,1,2,3,3,4,5,7]), random.choice([0,2,2,4,6,8,10])))
    R.append((random.choice([1,2,3,5]),None))
    if typ=='S': return ('S',L,random.choice([1,3,5,7,9]),0,R)
    if random.random()<0.1: return ('D',L,random.randint(2,12),None,[])
    return ('D',L,random.randint(2,12),random.choice([1,3,5,7,9,11]),R)
random.seed(int(sys.argv[1])); cnt=Counter(); ex={}
for _ in range(int(sys.argv[2])):
    cfg=gen()
    if not good(cfg) or viol(cfg) or danger(cfg): continue
    if any(k==1 and z==0 and i+1<len(cfg[4]) and cfg[4][i+1][0]==1 for i,(k,z) in enumerate(cfg[4])): continue
    try: nxt,r=step(cfg)
    except (Halt,Odd): cnt['halt']+=1; continue
    v=viol(nxt)
    if v:
        key=(r,v.split(' ')[0]); cnt[key]+=1
        ex.setdefault(key,[]).append((cfg,nxt))
for k,v in cnt.most_common(): print(v,k)
for k,l in ex.items():
    print(k)
    for a,b in l[:3]: print('   ',a,'\n -> ',b)
