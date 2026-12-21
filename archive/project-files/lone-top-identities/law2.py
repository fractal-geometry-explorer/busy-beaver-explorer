import sys; sys.path.insert(0,'.')
from law import runs
from ev import *
K=int(sys.argv[1]); W=W1()
for k in range(1,K+1):
    lg=derive_log(W)
    for n,Js in runs(lg):
        if n in (6,7) and k>4: continue
        u=[4**n-J for J in Js]
        rec=[u[i+1]-(16*u[i]+27-6*n) for i in range(len(u)-1)]
        # B relation guess with nA=n+1: u_i = 4J+2(n+1)-9
        print(k,n,len(Js),'u:',['%.4g'%x if abs(x)>10**6 else x for x in u],'J:',['%.4g'%x if abs(x)>10**6 else x for x in Js], 'recA-res:',['%.3g'%r if abs(r)>10**6 else r for r in rec])
    W,_=predict(W)
