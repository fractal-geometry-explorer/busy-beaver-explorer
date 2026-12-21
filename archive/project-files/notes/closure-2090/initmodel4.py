import pickle, sys, itertools
sys.path.insert(0,'.')
from levelmodel import Model
res=pickle.load(open('/tmp/epstack.pkl','rb'))
byA={A:st for steps,A,st,tail in res}; As=[A for steps,A,st,tail in res]
def topend(f,o):
    j,a,b=f; da,db=(4,4) if o==6 else (1,2)
    return (o,a-da,b+db,j+a-1)
def toframe(p):
    o,a,b,s=p; da,db=(4,4) if o==6 else (1,2)
    return (s+1-(a+da), a+da, b-db)
def chain(st):
    out=[]; above=st[-1][0]
    for sep,j,a,b in st[:-1][::-1]:
        if b is None: break
        out.append(((j,a,b), 4 if above.endswith('1') else 6)); above=sep
    return out
for A in As:
    i=As.index(A)
    if A<120000 or i+1>=len(As): continue
    A2=As[i+1]; c1=chain(byA[A]); c2=chain(byA[A2])
    best=None
    c2=[f for f,o in c2]
    for os_ in [None]:
        m=Model()
        for l,(f,o) in enumerate(c1): m.pend[l+1]=topend(f,o)
        try: z,ow=m.fill(2*A+2,1)
        except RuntimeError: continue
        pred=[toframe(m.pend[l]) for l in sorted(m.pend) if l<=len(c2)]
        sc=sum(1 for p,q in zip(pred,c2) if p==q)
        if best is None or sc>best[0]: best=(sc,os_,pred)
    print('A=%d chain %d -> next chain %d: %d match  pred %s  run %s'%(A,len(c1),len(c2),best[0],best[2],c2))
