from sim3 import *
import itertools
from fractions import Fraction
def out(v):
    r=run(M3,G(v[0],v[1],list(v[2:])),10**8)
    return decodeG(r[1]) if isinstance(r[0],int) else ('halt',)
def vec(o): return [o[1],o[2]]+list(o[3]) if o[0]=='G' else [o[1]]
def shape(o): return (o[0], len(o[3]) if o[0]=='G' else 0)
names=['a','b']+['c%d'%i for i in range(1,8)]
def fit(par, base=20):
    vals=[base+p for p in par]
    o0=out(vals); v0=vec(o0); grads=[]
    for i in range(len(vals)):
        v=list(vals); v[i]+=4; o=out(v)
        if shape(o)!=shape(o0): return None,(o0,o)
        grads.append([Fraction(x-y,4) for x,y in zip(vec(o),v0)])
    const=[Fraction(v0[j])-sum(grads[i][j]*vals[i] for i in range(len(vals))) for j in range(len(v0))]
    ex=[]
    for j in range(len(const)):
        ex.append(' + '.join([str(const[j])]+['%s*%s'%(grads[i][j],names[i]) for i in range(len(vals)) if grads[i][j]]))
    return shape(o0), ex
for k in range(0,4):
  if True:
    for par in itertools.product((0,1),repeat=k+2):
        sh,ex=fit(par)
        print(par, sh, ' | '.join(ex) if sh else ex)
