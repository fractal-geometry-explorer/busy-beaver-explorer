import sys, pickle; sys.path.insert(0,'.'); sys.path.insert(0,'/home/user/work/fs')
import msim
from fparse import frames
out=[]
s=msim.Sim()
orig=msim.match_unit_tail
def spy(li,t1):
    m=orig(li,t1)
    if m and t1 and m[2]==0:
        fr,tail=frames(li)
        out.append((s.steps,m[1],[(sep,f) for sep,f in fr[-12:]]))
    return m
msim.match_unit_tail=spy
msim.run(s,until_steps=float(sys.argv[1]))
pickle.dump(out,open('/tmp/epframes.pkl','wb'))
for st,A,fr in out[-6:]:
    print(A, [f for _,f in fr[-6:]])
