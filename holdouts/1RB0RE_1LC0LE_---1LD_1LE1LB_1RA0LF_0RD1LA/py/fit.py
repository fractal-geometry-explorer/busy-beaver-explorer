"""fit.py PHASEFILE [MOD]: group the phase transitions printed by phases.py by shape (every number >= 20 is a
variable) and by the residues of the input variables mod MOD (default 12), and fit every output variable as an affine
function of the input variables with exact rational arithmetic; a rule is reported when one affine map fits every
occurrence (checked on all of them)."""
import sys,re
from fractions import Fraction
from collections import defaultdict
BIG=20
def split(side):
    p=side.split()
    tag=p[1]; toks=p[2:]
    shape=[];vals=[]
    for t in toks:
        k,m=(t.split('^')+['1'])[:2]
        k=int(k); m=int(m)
        ks='K' if k>=BIG else str(k); ms='M' if m>=BIG else str(m)
        if k>=BIG: vals.append(k)
        if m>=BIG: vals.append(m)
        shape.append(ks if m==1 else f"{ks}^{ms}")
    return tag,' '.join(shape),vals
def solve(X,y):
    """exact affine fit y = c0 + sum c_i x_i; returns coefficients or None"""
    n=len(X[0])+1
    rows=[[Fraction(1)]+[Fraction(v) for v in x]+[Fraction(t)] for x,t in zip(X,y)]
    # gaussian elimination to find a consistent solution
    A=[r[:] for r in rows]; piv=[]; r=0
    for c in range(n):
        pr=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if pr is None: continue
        A[r],A[pr]=A[pr],A[r]
        A[r]=[v/A[r][c] for v in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0:
                f=A[i][c]; A[i]=[a-f*b for a,b in zip(A[i],A[r])]
        piv.append(c); r+=1
    for i in range(r,len(A)):
        if A[i][n]!=0: return None
    sol=[Fraction(0)]*n
    for i,c in enumerate(piv): sol[c]=A[i][n]
    return sol
if __name__=='__main__':
    MOD=int(sys.argv[2]) if len(sys.argv)>2 else 12
    G=defaultdict(list)
    for line in open(sys.argv[1]):
        a,b=line.rstrip('\n').split(' => ')
        ta,sa,va=split(a); tb,sb,vb=split(b)
        key=(ta,sa,tuple(v%MOD for v in va[:1]),tb,sb)
        G[key].append((va,vb))
    out=[]
    for key,S in G.items():
        if len(S)<2: continue
        nin=len(S[0][0])
        if len(S)<nin+2: continue
        fits=[]
        ok=True
        for j in range(len(S[0][1])):
            sol=solve([s[0] for s in S],[s[1][j] for s in S])
            if sol is None: ok=False; break
            fits.append(sol)
        if ok: out.append((len(S),key,fits))
    out.sort(key=lambda t:-t[0])
    for n,key,fits in out:
        nin=len(fits[0])-1
        names=['q']+[f"v{i}" for i in range(1,nin)]
        r=key[2][0] if key[2] else 0
        def f(sol):
            # substitute v0 = MOD*q + r
            sol=list(sol)
            if nin>=1: sol[0]=sol[0]+sol[1]*r; sol[1]=sol[1]*MOD
            terms=[str(sol[0])] if sol[0] else []
            for c,nm in zip(sol[1:],names):
                if c: terms.append(f"{c}*{nm}")
            return '+'.join(terms) or '0'
        print(n,'|',key[0],key[1],f'v0={MOD}q+{r}' if nin else '','=>',key[3],key[4],'|',' ; '.join(f(s) for s in fits))
