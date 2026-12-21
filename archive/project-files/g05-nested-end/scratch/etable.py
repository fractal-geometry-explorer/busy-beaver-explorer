from emap import E
from parseT import parseT
from formrun import X,Y,R
from tok import tk
def P(T):
    r=E(T)
    if len(r)<3: return r
    p=parseT(r[1])
    return (r[0], p if p else "UNP "+tk(r[1]), r[2])
for F,name in ((X,"X"),(Y,"Y")):
  for i in range(0,9):
    for m in [1,2,3,4,5,6,7,8,"E"]:
        ms=[m,7,2] if m!="E" else []
        T=F(i,ms)
        print(name,i,m,"->",P(T))
