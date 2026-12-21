from sim3 import *
import itertools, sys
from fractions import Fraction
def out(a,cs,maxr=4):
    w=S(a,list(cs))
    for i in range(maxr):
        r=run(M3,w,10**8)
        if not isinstance(r[0],int): return ('halt',)
        w=r[1]; d=decode(w)
        if d[0]!='?': return d+(i+1,)
    return ('?',)
def vec(o): return [o[1]]+list(o[2]) if o[0]=='S' else [o[1]]
def shape(o): return (o[0], len(o[2]) if o[0]=='S' else 0, o[-1])
names=['a']+['c%d'%i for i in range(1,8)]
def fit(a0, par, base=20):
    vals=[base+p for p in par]
    o0=out(a0,vals); 
    if o0[0] in('?','halt'): return o0,None
    v0=vec(o0); grads=[]
    for i in range(len(vals)):
        v=list(vals); v[i]+=4; o=out(a0,v)
        if o[0] in ('?','halt') or shape(o)!=shape(o0): return ('shape changes',o0,o),None
        grads.append([Fraction(x-y,4) for x,y in zip(vec(o),v0)])
    const=[Fraction(v0[j])-sum(grads[i][j]*vals[i] for i in range(len(vals))) for j in range(len(v0))]
    ex=[' + '.join([str(const[j])]+['%s*%s'%(grads[i][j],names[i+1]) for i in range(len(vals)) if grads[i][j]]) for j in range(len(const))]
    return shape(o0), ex
for k in range(1,5):
    for par in itertools.product((0,1),repeat=k):
        sh,ex=fit(0,par); print('S(0;',par,')',sh,' | '.join(ex) if ex else '')
