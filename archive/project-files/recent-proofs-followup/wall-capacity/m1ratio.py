import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import stackmodel as S
K=int(sys.argv[1]); seen={():0}; q=[()]
while q:
    lv=q.pop()
    for s in (0,1):
        r=S.step(list(lv),s)
        if r is None: print('NEG',lv,s); continue
        nl=tuple(r[0])
        if max([k for k,_ in nl]+[0])>K or len(nl)>14: continue
        if nl not in seen: seen[nl]=1; q.append(nl)
print(len(seen))
pairs=[]
for l in seen:
    l2=[x for x in l if x!=(0,True)]
    for i in range(len(l2)-1):
        if l2[i][0]>0: pairs.append((l2[i+1][0]/l2[i][0],l2[i],l2[i+1],l))
pairs.sort(key=lambda p:p[0])
for p in pairs[:15]: print(p[:3])
