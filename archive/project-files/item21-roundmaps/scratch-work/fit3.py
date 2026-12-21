from sim3 import *
import itertools, sys
from fractions import Fraction
def out(a,cs):
    r=run(M3,S(a,list(cs)),10**8)
    return decode(r[1]) if isinstance(r[0],int) else ('halt',)
def fit(par, k, base=20):
    # vary each var by 2 (keeping parity) around base values
    vals=[base+p for p in par]
    o0=out(vals[0],vals[1:])
    res={'shape':(o0[0], len(o0[2]) if o0[0]=='S' else 0)}
    def vec(o): return [o[1]]+list(o[2]) if o[0]=='S' else [o[1]]
    v0=vec(o0); grads=[]
    for i in range(len(vals)):
        v=list(vals); v[i]+=4
        o=out(v[0],v[1:])
        if (o[0], len(o[2]) if o[0]=='S' else 0)!=res['shape']: return ('shape changes',o0,o)
        grads.append([Fraction(x-y,4) for x,y in zip(vec(o),v0)])
    # constant term: v0 - sum grads*vals
    const=[Fraction(v0[j])-sum(grads[i][j]*vals[i] for i in range(len(vals))) for j in range(len(v0))]
    return res['shape'], const, grads
names=['a']+['c%d'%i for i in range(1,8)]
def show(par):
    r=fit(par,len(par)-1)
    if r[0]=='shape changes': print(par,r); return
    shape,const,grads=r
    exprs=[]
    for j in range(len(const)):
        terms=[str(const[j])]+['%s*%s'%(grads[i][j],names[i]) for i in range(len(par)) if grads[i][j]!=0]
        exprs.append(' + '.join(terms))
    print(par, shape, ' | '.join(exprs))
if __name__=='__main__':
    for k in range(1,5):
        for par in itertools.product((0,1),repeat=k+1):
            show(par)
