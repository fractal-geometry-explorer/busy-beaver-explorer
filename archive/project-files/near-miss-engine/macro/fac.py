import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import *
from look import tokR, tokL
import collections
def ab(t): 
    if t[0]=='D': n=int(t[1:]); return 'D%s'%(n if n<3 else '+')
    return t
m=Mac(); N=int(sys.argv[1]); F=collections.Counter(); FL=collections.Counter(); W=int(sys.argv[2])
seen=0
for it in range(N):
    m.step()
    if m.mode[0]=='mac' and m.find()[0] not in ('left','right'):
        seen+=1
        r=['^']+[ab(t) for t in tokR(m.R)]+['$']
        for i in range(len(r)-W+1):
            w=r[i:i+W]
            if 'T' in w or '^' in w or '?1' in w: F[' '.join(w)]+=1
        l=''.join(str(g(m.L,i)) for i in range(len(m.L)))
        for i in range(len(l)-5): FL[l[i:i+6]]+=1
print(seen)
for k,v in sorted(F.items()): print(v,k)
print(len(FL), sorted(FL)[:80])
