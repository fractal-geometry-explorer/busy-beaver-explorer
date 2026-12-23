# Small-scale probe of Lemma 1 (steering): records b_i + 3^(a_i) H, L steps, H < 2^L.
# u_i(H) = (#odd steps of record i) - L/2.  The lemma says the ball of radius rho lies in conv{u(H): H permitted}
# (permitted: every count in [0.4L, 0.6L]) when the exponents are separated by more than L and lie in a window w^C.
# support(lam) = max_H <lam,u(H)> ; the ball of radius rho is in the hull iff support(lam) >= rho for all unit lam.
import numpy as np, itertools, math, sys
L=int(sys.argv[1]) if len(sys.argv)>1 else 16
N=1<<L; H=np.arange(N,dtype=np.int64)
def counts(b,a):
    x=(b+pow(3,a,N)*H)%N        # the odd count over L steps depends only on the value mod 2^L
    u=np.zeros(N,dtype=np.int64)
    for _ in range(L):
        p=x&1; u+=p; x=np.where(p==1,(3*x+1)>>1,x>>1)
    return u
def minsupport(recs,ntry=400,seed=1):
    U=np.stack([counts(b,a) for b,a in recs]).astype(float)
    perm=np.all((U>=0.4*L)&(U<=0.6*L),axis=0)
    V=(U-L/2)[:,perm]
    rng=np.random.default_rng(seed); m=len(recs)
    lams=[np.array(s,float) for s in itertools.product([-1,0,1],repeat=m) if any(s)]
    lams+=list(rng.normal(size=(ntry,m)))
    best=min((float(((l/np.linalg.norm(l))@V).max()),tuple(float(v) for v in np.round(l/np.linalg.norm(l),2))) for l in lams)
    return best, perm.mean()
print("L =",L)
for name,recs in [
  ("separated: a=0,40,95 b=0",[(0,0),(0,40),(0,95)]),
  ("separated, mixed offsets",[(1,0),(5,37),(-7,81)]),
  ("neighbours a=0,1,2",[(0,0),(0,1),(0,2)]),
  ("equal exponents, offsets 0,1",[(0,7),(1,7)]),
  ("equal exponents, offsets 0,2^6",[(0,7),(64,7)]),
  ("gap = 2^(L-6)",[(0,3),(0,3+(1<<(L-6)))]),
  ("gap = 2^(L-4)",[(0,3),(0,3+(1<<(L-4)))]),
  ("gap = 2^(L-3)",[(0,3),(0,3+(1<<(L-3)))]),
  ("gap = 2^(L-2) (period of 3 mod 2^L)",[(0,3),(0,3+(1<<(L-2)))]),
  ("gap = 3*2^(L-2)+0, three records",[(0,3),(0,50),(0,3+3*(1<<(L-2)))]),
]:
    (s,lam),pf=minsupport(recs)
    print("%-42s min support %.3f at lambda %s  (permitted fraction %.2f)"%(name,s,lam,pf),flush=True)
