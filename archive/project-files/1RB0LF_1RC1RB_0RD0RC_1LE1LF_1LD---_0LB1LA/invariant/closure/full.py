import sys,pickle
sys.path.insert(0,'/tmp/inv/cl')
import ng2, gfp
ng2.DIRECTZERO=True
gfp.BIGONLY=False
from ng2 import D3
exec(open('/tmp/inv/cl/cand2.py').read().split("G,words=")[0].split("from cand import check")[1])
J={1:jdfa({2,3}),2:jdfa({3,0},3)}
def zok(Za): return (Za[1]%4)==1
def target_of(t):
    Ka,Za=t
    if not zok(Za): return None
    if Ka[0]=='E':
        K=Ka[1]
        if K<2 or K%4 not in (1,2): return None
        return J[K%4]
    if Ka[1] in (1,2): return J[Ka[1]]
    return None
tags=[(('B',k),z) for k in (1,2) for z in [('E',1),('E',5),('E',9),('B',1)]]+[(('E',K),('B',1)) for K in (2,5,6,9,10)]
allok=True
for t in tags:
    k=t[0][1]%4
    Pk=ng2.pre3(target_of,t)
    bad=ng2.minimize3(ng2.product3(J[k],Pk,lambda a,b:a and not b))
    ex=ng2.shortest(bad) if bad.F else None
    if ex is not None: allok=False
    print(t,"closed" if ex is None else "NOT closed e.g. "+ex,flush=True)
print("ALL CLOSED" if allok else "not closed")
