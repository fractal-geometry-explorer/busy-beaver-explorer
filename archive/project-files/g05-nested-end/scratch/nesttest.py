from formrun import go,X,Y,R
from tok import tk
from parseT import parseT
import sys
cases=[("X(0,[2,2])",),("X(1,[2,2])",),("X(2,[2,2])",),("X(3,[2,2])",),("Y(0,[2,2])",),("Y(1,[2,2])",),("Y(2,[2,2])",),("'0001'",)]
for (Ts,) in cases:
  for r,ds in ((6,"1,1,3"),(12,"1,5"),(6,"3,1"),(18,"1")):
    T=eval(Ts)
    res=go(r,ds,T,400,show=False)
    if not res: print(Ts,r,ds,"no events"); continue
    rr,dd,TT,p=res[0]
    print(Ts,r,ds,"->",rr,dd,"|",p if p else "UNP "+tk(TT), "   before:",tk(T))
