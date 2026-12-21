import pickle, sys
sys.path.insert(0,'.')
from levelmodel import Model
out=pickle.load(open('/tmp/epframes.pkl','rb'))
byA={A:fr for st,A,fr in out}
As=[A for st,A,fr in out]
def topend(f,o):
    j,a,b=f
    da,db=(4,4) if o==6 else (1,2)
    return (o,a-da,b+db,j+a-1)
def toframe(p):
    o,a,b,s=p
    da,db=(4,4) if o==6 else (1,2)
    return (s+1-(a+da), a+da, b-db)
for A in As:
    if A<120000 or A not in byA: continue
    i=As.index(A)
    if i+1>=len(As): break
    A2=As[i+1]; fr=byA[A]; fr2=byA[A2]
    best=None
    for o1 in (4,6):
      for o2 in (4,6):
        m=Model(); m.pend[1]=topend(fr[-2][1],o1); m.pend[2]=topend(fr[-3][1],o2)
        try: z,ow=m.fill(2*A+2,1)
        except RuntimeError as ex: continue
        Ap=3*A+2-(ow if z==6 else 0)
        p1=toframe(m.pend[1]) if 1 in m.pend else None
        p2=toframe(m.pend[2]) if 2 in m.pend else None
        sc=(Ap==A2)+(p1==fr2[-2][1])+(p2==fr2[-3][1])
        if best is None or sc>best[0]: best=(sc,o1,o2,Ap,p1,p2)
    print('A=%d best score %d (o1=%d o2=%d): A\' %s, frame1 %s vs %s, frame2 %s vs %s'%(A,best[0],best[1],best[2],'ok' if best[3]==A2 else best[3],best[4],fr2[-2][1],best[5],fr2[-3][1]))
