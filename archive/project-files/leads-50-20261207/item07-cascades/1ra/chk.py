from arms import *
from q import *
from ind import vh
import random,sys
random.seed(3)
def mc(r): return 2 if r is None else r
kn0=lambda G: knext(0,G)
kn20=lambda G: knext2(0,G)
fails={}
for fam in sys.argv[1].split(','):
    p=int(fam[2]); 
    for it in range(20000):
        s=random.randint(0,3); n=random.randint(0,3)
        X=rtail()
        if mres(X)==0 or nmis(X)>1: continue
        S=rl(X); t=2*s+p
        r=apply(fam,[s,n],S)
        if r is None: continue
        C,a2,G2,j=r
        G=[2]*t+[1]+X
        V=vh(1,G); V2=vh(1,G2)
        F={'a1':a2==1,'nm':nmis(G2)<=2,'vh2':V2<=V+2,'vh3':mc(mres(G2))==1 or 2*V2<=V+3,
           'ne2':mc(mres(G2))!=2,'ne0':mc(mres(G2))!=0,'ne1':mc(mres(G2))!=1,'low':mres(G2) is None or lowv(1,G2)==1,'low1':lowv(1,G2)==1,
           'ps':psum(G2)<=t+psum(X)+2,'kn':mc(mres(G2))!=1 or t+1<=kn0(G2),
           'm2a':mc(mres(G2))==1 or mc(mres2(G2))==2,
           'm2b':mc(mres2(G2))==2 or (mc(mres2(G2))==mc(mres(X)) and kn20(G2)<=t+kn0(X)),
           'kX':mc(mres2(G2))==2 or (mres(X) is not None and kn0(X)>=1),
           'F':mc(mres(G2))==2 or mc(mres(X))!=2}
        for k,v in F.items():
            if not v: fails.setdefault((fam,k),(s,n,X,G2))
for k in sorted(fails): print(k,fails[k])
