import itertools
from tab import run
Xs={'T':[(5,5)],'Z':[(0,5)],'B':[]}
res={}
for L in (1,2,3):
    cf=[]
    for cs in itertools.product(range(0,9),repeat=L):
        for xn,X in Xs.items():
            cf.append(([(0,0)]+[(2,c) for c in cs]+X,[3,9]))
    out=run(cf)
    for c,o in zip(cf,out):
        cs=tuple(x[1] for x in c[0][1:] if x[0]==2)
        xn='T' if (5,5) in c[0] else ('Z' if (0,5) in c[0] else 'B')
        res[(cs,xn)]=(o=='HALT')
H=sorted(k for k,v in res.items() if v)
print(len(H))
for k in H: print(k)
