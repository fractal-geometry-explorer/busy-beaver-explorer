import sys,pickle
sys.path.insert(0,'/tmp/inv/cl')
import ng2, gfp, full4, zrule
ng2.DIRECTZERO=True; gfp.BIGONLY=False
ml=int(sys.argv[1]); couple=sys.argv[2]=='1'
r2 = lambda e,b: (e%4!=3) or (b%4==2)
Z=zrule.zdfa()
mk=lambda f,emin: ng2.minimize3(ng2.product3(full4.jdfa(f,emin,ml),Z,lambda x,y:x and y))
J1=mk(full4.base({2,3},2),2); J2=mk(full4.base({3,0},3),3)
JE2=mk(full4.coupled({3,0},3,r2),3) if couple else J2
L={('B',1):J1,('B',2):J2,('E',2):JE2,('E',5):J1,('E',6):J2,('E',9):J1,('E',10):J2}
def target_of(t):
    Ka,Za=t
    if Za[1]%4!=1: return None
    if Ka[0]=='E': return L.get(Ka)
    return L.get(Ka)
tags=[(('B',k),z) for k in (1,2) for z in [('E',1),('E',5),('E',9),('B',1)]]+[(('E',K),('B',1)) for K in (2,5,6,9,10)]
G,words=pickle.load(open('/tmp/inv/cl/grams2_m14.pkl','rb'))
ok=True
for t in tags:
    S=L[t[0]]
    Pk=ng2.pre3(target_of,t)
    bad=ng2.minimize3(ng2.product3(S,Pk,lambda a,b:a and not b))
    if bad.F: ok=False; print(ml,couple,t,"NOT closed e.g.",ng2.shortest(bad),flush=True)
print(ml,couple,"ALL CLOSED" if ok else "not closed")
