import sys, pickle; sys.path.insert(0,'.'); sys.path.insert(0,'/home/user/work/fs')
import msim
from fgram import stack
s=msim.Sim(); orig=msim.match_unit_tail; res=[]
def spy(li,t1):
    m=orig(li,t1)
    if m and t1 and m[2]==0:
        L,R=msim.norm(s.c); st,tail=stack(L[-300:])
        res.append((s.steps,m[1],st,tail))
    return m
msim.match_unit_tail=spy
msim.run(s,until_steps=float(sys.argv[1]))
pickle.dump(res,open('/tmp/epstack.pkl','wb'))
for steps,A,st,tail in res[-3:]:
    print('A=%d'%A); print('   ', ' '.join('[%s](%d,%d,%s)'%(sep[-6:],j,a,b) for sep,j,a,b in st[-12:]), ' tail',tail[:20])
