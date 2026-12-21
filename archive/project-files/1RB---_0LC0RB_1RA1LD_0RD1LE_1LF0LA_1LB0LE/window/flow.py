import sys; sys.path.insert(0,'.')
from vx import VX,M1
from epochmap import counter
x=VX(M1); x.start()
while x.round_no<4*7: x.round()
for e in range(7,30):
    X=counter(x)
    y=VX(M1); y.t=[int(c) for c in X]; y.V(0,2047); y.t=y.t[1:]
    L=len(y.t)
    y.prof={}; y.V(0,253954)
    # last cell index visited and visits arriving at the last few visited cells
    ks=sorted(y.prof); last=ks[-1]
    tl=[(k,y.prof[k]) for k in ks[-6:]]
    toks=[X[i:i+4] for i in range(0,len(X),4)]
    nD=toks.count('1100'); nd=len(toks)-nD
    print(e,'len',len(X),'D',nD,'digits',nd,'L',L,'last visited',last,'tail',tl)
    for _ in range(4): x.round()
