import sys; sys.path.insert(0,'.')
from vx import VX,M1
from epochmap import counter
from fractions import Fraction as F
m={'0110':0,'0010':1,'1100':'D','0000':0}
def val(X):
    X=X.rstrip('0'); X+='0'*((-len(X))%4); w=0; v=F(0); prof=[]
    for i in range(0,len(X),4):
        t=m[X[i:i+4]]
        if t=='D': w-=1
        else: v+=t*F(2)**w; w+=1
        prof.append(w)
    return v,prof
x=VX(M1); x.start()
while x.round_no<4*int(sys.argv[1]): x.round()
for e in range(int(sys.argv[1]),int(sys.argv[2])):
    X=counter(x); v0,p0=val(X)
    y=VX(M1); y.t=[int(c) for c in X]; y.V(0,2047); v1,p1=val(''.join(map(str,y.t)))
    y.t=y.t[1:]
    for k in range(10): y.V(0,1)
    v10,p10=val(''.join(map(str,y.t)))
    y.V(0,253944); vf,pf=val(''.join(map(str,y.t)))
    print(e,'V0 %.6f'%float(v0),'after2047 %.6f'%float(v1),'after wave %.6f'%float(v10),'final %.6f'%float(vf),'final w',p10[-1],pf[-1],'2*(v1)-v10 %.6f'%float(2*v1-v10))
    for _ in range(4): x.round()
