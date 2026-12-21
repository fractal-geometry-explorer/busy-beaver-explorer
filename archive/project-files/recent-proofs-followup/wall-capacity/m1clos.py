import sys,random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import stackmodel as S
random.seed(1)
def ok(l):
    return all(l[i][0]<=l[i+1][0] for i in range(len(l)-1))
fails={}
for t in range(200000):
    L=random.randint(1,5)
    ks=sorted(random.randint(0,60) for _ in range(L))
    lv=[(k,random.random()<0.5) for k in ks]
    if any(x==(0,True) for x in lv[:-1]): continue
    for s in (0,1):
        r=S.step(lv,s)
        if r is None: fails.setdefault('neg',[]).append((lv,s)); continue
        if not ok(r[0]): fails.setdefault('order',[]).append((lv,s,r[0]))
for k,v in fails.items(): print(k,len(v),v[:6])
