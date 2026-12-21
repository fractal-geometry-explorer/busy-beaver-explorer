"""Check batched jumps against the unbatched lazy simulator (itself checked against raw runs): every configuration of
the batched run must appear, in order, in the unbatched run."""
import sys, time
from lazy5 import Batched, Lazy3, materialize
def spec(x):
    if x=='-': return None
    F,B,l=x.split(','); return (F,B,int(l))
tm,ls,rs,N,maxN,budget=sys.argv[1],spec(sys.argv[2]),spec(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6])
K=80
b=Batched(tm,ls,rs); b.jumps=0; b.jumped=0; u=Lazy3(tm,ls,rs); t0=time.time()
def snap(z): return (z.pos,z.q,z.h,materialize(z.Ls,K),materialize(z.Rs,K))
matched=0; used=0
for i in range(N):
    j0=b.jumps
    b.run_batched(1,maxN)
    if b.jumps==j0 and i%50: continue
    s=snap(b)
    while used<budget:
        if u.pos==s[0] and u.q==s[1] and u.h==s[2] and snap(u)==s: break
        u.run(1); used+=1
    else:
        print('NO MATCH at batched iteration',i,'jumps',b.jumps,'periods',b.jumped, getattr(b,'lastjump',None), 'raw b %d u %d'%(b.rawsteps(),u.rawsteps())); break
    matched+=1
print(tm,'checked',matched,'configurations; jumps',b.jumps,'periods',b.jumped,'unbatched iterations',used,'%.1fs'%(time.time()-t0))
print('raw steps batched %d unbatched %d'%(b.rawsteps(), u.rawsteps()))
