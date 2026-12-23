# Ideal model of a copied run: the replayed stretch of history is a simple random walk, every cell read for the
# first time is a fair coin that must match, and a mismatch ends the run. Then P(L > j) = E[2^-(R_j - 1)] with R_j the
# number of distinct cells among the first j+1 positions, and E[L] = sum_r r * 2^-(r-1) = 4 exactly.
# Exact dynamic programme over (range r, position within the range).
import numpy as np, sys
J=int(sys.argv[1]) if len(sys.argv)>1 else 4096
RM=200
# state: dict r -> vector over position 0..r-1 of probability*weight ; weight 2^-(r-1) folded in
cur={1:np.array([1.0])}
surv=[1.0]   # P(L>0)=1 : step 0 always taken
for j in range(1,J+1):
    nxt={}
    for r,v in cur.items():
        a=nxt.setdefault(r,np.zeros(r)); 
        if r>1:
            a[1:]+=0.5*v[:-1]; a[:-1]+=0.5*v[1:]
        if r<RM:
            b=nxt.setdefault(r+1,np.zeros(r+1))
            b[0]+=0.5*v[0]*0.5          # step left off the range: new cell, coin must match
            b[r]+=0.5*v[r-1]*0.5        # step right off the range
    cur={r:v for r,v in nxt.items() if v.sum()>1e-300}
    surv.append(sum(v.sum() for v in cur.values()))
surv=np.array(surv)
print("E[L] =",surv.sum())
for z in range(0,13):
    k=2**z
    if k-1<=J: print(z,k,"P(L>=k) =",surv[k-1])
print("E[L^2] =",(surv*(2*np.arange(len(surv))+1)).sum())
