import sys; sys.path.insert(0,'.')
from prov import *
K=int(sys.argv[1]); h=run(K)
def info(k):
    W,T=h[k-1]; lg=derive_log(W); ti=tokidx(W)
    out={}
    cur=None
    for idx,(kind,b,a,inf) in enumerate(lg):
        if kind=='gap': cur=inf[0]
        if kind=='tail': out.setdefault('tails',[]).append((a[0],a[1],idx))
        if kind=='odd': out.setdefault('odds',[]).append((b[0],b[1],cur,idx))
    return out,lg,W,T,ti
for r in range(int(sys.argv[2]),K+1,int(sys.argv[3])):
    o,lg,W,T,ti=info(r)
    for (N,y0,idx) in o.get('tails',[]):
        if N!=int(sys.argv[4]): continue
        # next odd after this tail
        od=[x for x in o['odds'] if x[3]>idx][:1]
        if not od: continue
        nb,yodd,gi,_=od[0]
        tag=T[ti.index(gi)]
        # find writer round: strip rest()
        t=tag
        while t[0]=='rest': t=t[2]
        w=t[1]
        ow,_,_,_,_=info(w)
        y0w=[y for (N2,y,i2) in ow['tails'] if N2==N]
        print(r,'N',N,'yodd-N',yodd-N,'writer',w,tag[0], 'y0r-y0w', [y0-x for x in y0w])
