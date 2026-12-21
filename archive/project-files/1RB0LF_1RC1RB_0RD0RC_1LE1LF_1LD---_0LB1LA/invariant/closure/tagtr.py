import sys
exec(open('/tmp/inv/cl/zpar.py').read().split("def examples")[0])
from fix import minimize
def nonempty(D): return bool(minimize(D).F)
def isall(D):
    D=minimize(D); return len(D.d)==1 and D.F=={0}
tags=[(k,z) for k in range(4) for z in range(4)]
for K in [32,33,34,35,2,5,6,9,10,13,14,17,18,1,3]:
    res=[]
    for t in tags:
        D=lang(K,1,{t})
        if nonempty(D): res.append((t,'ALL' if isall(D) else 'some'))
    print("K",K,"(z=1) ->",res,flush=True)
