import sys,random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import stackmodel as S
al=float(sys.argv[1]); be=float(sys.argv[2])
random.seed(2)
def ok(l):
    l=[x for x in l if x!=(0,True)]
    return all(l[i+1][0]>=al*l[i][0]+be for i in range(len(l)-1))
fails={}
n=0
for t in range(300000):
    L=random.randint(1,4)
    ks=[random.randint(0,30)]
    for i in range(L-1): ks.append(int(al*ks[-1]+be)+random.choice([0,0,1,2,3,random.randint(0,200)]))
    lv=[(k,random.random()<0.5) for k in ks]
    # allow C0 at bottom positions
    if random.random()<0.3: lv=[(0,True)]*random.randint(1,3)+lv
    for s in (0,1):
        r=S.step(lv,s); n+=1
        if r is None: fails.setdefault('neg',[]).append((lv,s)); continue
        if not ok(r[0]): fails.setdefault('order',[]).append((lv,s,r[0]))
print(n)
for k,v in fails.items(): print(k,len(v),v[:6])
