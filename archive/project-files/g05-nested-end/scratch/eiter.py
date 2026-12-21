import sys
from emap import E
from parseT import parseT
from formrun import X,Y,R
from tok import tk
T=eval(sys.argv[1])
for k in range(int(sys.argv[2])):
    r=E(T)
    if len(r)<3: print(r); break
    T=r[1]; p=parseT(T)
    print(r[0],r[2],p if p else "UNP "+tk(T))
    if p==("P",): break
