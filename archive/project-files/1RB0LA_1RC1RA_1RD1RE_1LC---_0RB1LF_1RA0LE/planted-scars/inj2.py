# realistic scar births: at each real S-at-defect event (defect k>=2 then chain (k2,z2) with z2 finite),
# replace k2 by 2 (as if that chain had been charged) so the step creates a scar (1,z2); follow it.
import sys, pickle
from charge_life import sym_step
from ex import cfg
N=int(float(sys.argv[1]))
ev=[]; x=cfg
for n in range(N):
    t,L,c,g,R=x
    if t=='S' and len(R)>=2 and R[0][1]==0 and R[0][0]>=2 and R[1][1] is not None and R[1][0]>=3:
        ev.append((n,x))
    x,_=sym_step(x)
print('events',len(ev),flush=True)
pickle.dump(ev,open('defev.pkl','wb'))
def isdanger(x):
    t,L,c,g,R=x
    return t=='S' and len(R)>=2 and R[0][1]==0 and R[0][0]>=2 and R[1][0]==1 and R[1][1] is not None
def has(x):
    t,L,c,g,R=x
    return any(k==1 and z is not None for (k,z) in R) or (t=='D' and c==2 and g is not None)
res={'closed':0,'danger':0,'timeout':0}
for n,x in ev:
    t,L,c,g,R=x
    R2=list(R); R2[1]=(2,R[1][1]); y=(t,list(L),c,g,R2)
    out='timeout'
    y,_=sym_step(y)
    for st in range(3_000_000):
        if isdanger(y): out='danger'; break
        y,_=sym_step(y)
        if not has(y): out='closed'; break
    res[out]+=1
    print(n,'z2',R[1][1],'k',R[0][0],'c',c,'pos',len(R),out,st,flush=True)
print(res)
