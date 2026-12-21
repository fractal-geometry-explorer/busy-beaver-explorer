import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import stackmodel as S
K=int(sys.argv[1])
seen={():0}; q=[()]; bad=[]
while q:
    lv=q.pop()
    for s in (0,1):
        r=S.step(list(lv),s)
        if r is None: bad.append((lv,s)); continue
        nl=tuple(r[0])
        if max([k for k,_ in nl]+[0])>K or len(nl)>int(sys.argv[2]): continue
        if nl not in seen: seen[nl]=1; q.append(nl)
print(len(seen),'states; negative:',len(bad),bad[:5])
mx=max(len(l) for l in seen); print('max items',mx)
# check ratios
import collections
c=collections.Counter()
for l in seen:
    for i in range(len(l)-1):
        (a,pa),(b,pb)=l[i],l[i+1]
        c[(pa,pb, 'b>=a' if b>=a else 'b<a')]+=1
print(c)
# K'(0) buried
print('buried closed0', sum(1 for l in seen if any(x==(0,True) for x in l[:-1])))
ex=[l for l in seen if any(l[i+1][0]<l[i][0] for i in range(len(l)-1))]
print(sorted(ex,key=len)[:20])
def fmt(l): return ' '.join(('C' if p else 'O')+str(k) for k,p in l)
for l in sorted(seen,key=lambda l:(len(l),l)):
    if not any(x==(0,True) for x in l): print(fmt(l))
