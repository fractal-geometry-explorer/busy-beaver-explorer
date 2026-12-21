import random, sys
from tab import run
from canon import canon
from sim import ev
from collections import Counter
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
def lev():
    k=random.random()
    n=2 if k<0.4 else 0 if k<0.55 else random.randint(3,10)
    return (n,random.choice([0,1,2,3,4,5,6,7,9,14,30]))
bad=lambda s,r: s[0]==(0,0) and len(s)>1 and s[1][0]==2 and r and r[0]>=1
cf=[]
while len(cf)<N:
    s=canon([lev() for _ in range(random.randint(1,7))])
    r=[random.choice([0,1,1,2,2,3,3,4,5,6,7,9,20]) for _ in range(random.randint(1,7))]
    while r and r[-1]==0: r.pop()
    if r and not bad(s,r) and s[0][1]>=int(sys.argv[3]) and not any(r[i]==0 and r[i+1]==0 for i in range(len(r)-1)): cf.append((s,r))
out=run(cf); ok=0; mis=Counter(); un=Counter(); ex={}
def key(s,r): return (min(r[0],5), min(r[1],3) if len(r)>1 else 'E', min(r[2],3) if len(r)>2 else 'E', min(s[0][0],3), min(s[0][1],3), min(s[1][0],3) if len(s)>1 else 'E')
for (s,r),o in zip(cf,out):
    if isinstance(o,str) and o!='HALT': continue
    p=ev(s,r)
    if p is None: un[key(s,r)]+=1; ex.setdefault(('u',key(s,r)),((s,r),o)); continue
    if o!='HALT' and (list(p[0]),list(p[1]))==(list(o[0]),list(o[1])): ok+=1
    else: mis[key(s,r)]+=1; ex.setdefault(('m',key(s,r)),((s,r),o,p))
print('ok',ok,'mis',sum(mis.values()),'unk',sum(un.values()))
for k,v in mis.most_common(12): print('MIS',v,k,ex[('m',k)])
for k,v in un.most_common(12): print('UNK',v,k,ex[('u',k)])
