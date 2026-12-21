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
for A in As:
    i=As.index(A)
    if A<120000 or i+1>=len(As): continue
    A2=As[i+1]
    comp=[(j,a,b) for sep,j,a,b in byA[A][:-1] if b is not None and (j>=10 or a>=10)][::-1]
    comp2=[(j,a,b) for sep,j,a,b in byA[A2][:-1] if b is not None and (j>=10 or a>=10)][::-1]
    L=min(4,len(comp)); best=None
    for os_ in itertools.product((4,6),repeat=L):
        m=Model()
        for l in range(L): m.pend[l+1]=topend(comp[l],os_[l])
        try: z,ow=m.fill(2*A+2,1)
        except RuntimeError: continue
        pred=[toframe(m.pend[l]) if l in m.pend else None for l in range(1,4)]
        sc=sum(1 for l in range(3) if l<len(comp2) and pred[l]==comp2[l])
        if best is None or sc>best[0]: best=(sc,os_,pred)
    print('A=%d levels given %d: matches %d/3  pred %s  run %s'%(A,L,best[0],best[2],comp2[:3]))
