"""The round map on three-block round starts [b, c, d] as a piecewise linear map, like roundfit.py for two blocks:
one round of atm.py from every start with b <= N and 3 <= c, d <= N, grouped by (b mod Mb, c mod Mc, d mod Md); a
class is linear when all its starts give the same number of blocks and each block is one affine function of
(b, c, d) on the class (exact rationals, checked on every start).  Prints the share of linear classes at several
moduli, the even branches, and the odd branches at (b, c, d) mod 4.

usage: roundfit3.py <machine> [N]     (default N = 72; about five minutes)"""
import collections
import sys
from fractions import Fraction as F

import atm
import roundfit

m = sys.argv[1]; P = atm.MACHINES[m]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 72
M = {(b, c, d): roundfit.round1(P, [b, c, d]) for b in range(1, N + 1) for c in range(3, N + 1) for d in range(3, N + 1)}
def solve(A,y):
    n=len(A); A=[list(map(F,r))+[F(v)] for r,v in zip(A,y)]
    for i in range(n):
        p=next((r for r in range(i,n) if A[r][i]!=0),None)
        if p is None: return None
        A[i],A[p]=A[p],A[i]; A[i]=[x/A[i][i] for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]!=0: A[r]=[x-A[r][i]*z for x,z in zip(A[r],A[i])]
    return [A[i][n] for i in range(n)]
def affine(pts):
    # find 4 affinely independent points
    base=[pts[0]]
    for p in pts[1:]:
        cand=base+[p]
        rows=[[q[0][i]-cand[0][0][i] for i in range(3)] for q in cand[1:]]
        # rank check
        R=[list(map(F,r)) for r in rows]; rank=0
        for col in range(3):
            piv=next((r for r in range(rank,len(R)) if R[r][col]!=0),None)
            if piv is None: continue
            R[rank],R[piv]=R[piv],R[rank]
            for r in range(len(R)):
                if r!=rank and R[r][col]!=0:
                    f=R[r][col]/R[rank][col]; R[r]=[x-f*z for x,z in zip(R[r],R[rank])]
            rank+=1
        if rank==len(rows): base=cand
        if len(base)==4: break
    if len(base)<4: return None
    A=[[q[0][0],q[0][1],q[0][2],1] for q in base]; res=[]
    for t in range(len(pts[0][1])):
        co=solve(A,[q[1][t] for q in base])
        if co is None: return None
        res.append(co)
    for x,out in pts:
        for t,co in enumerate(res):
            if co[0]*x[0]+co[1]*x[1]+co[2]*x[2]+co[3]!=out[t]: return None
    return res
def show(r):
    o=[]
    for co in r:
        ts=[('%s·%s'%(a,v) if a!=1 else v) for a,v in zip(co[:3],'bcd') if a!=0]+(['%s'%co[3]] if co[3] else [])
        o.append(' + '.join(ts).replace('+ -','- '))
    return '['+', '.join(o)+']'
def table(Mb,Mc,Md,par=None):
    cls=collections.defaultdict(list)
    for x,v in M.items():
        if (par is None or x[0]%2==par) and x[0]>=Mb+4 and x[1]>=Mc+6 and x[2]>=Md+6: cls[(x[0]%Mb,x[1]%Mc,x[2]%Md)].append((x,v))
    res={};un=[];n=0
    for k,pts in sorted(cls.items()):
        r=None
        if not any(isinstance(v,str) for _,v in pts) and len(set(len(v) for _,v in pts))==1: r=affine(pts)
        if r: res[k]=r; n+=len(pts)
        else: un.append(k)
    return res,un,n
cnt=collections.Counter(v if isinstance(v,str) else len(v) for v in M.values()); print(m,'starts',len(M),sorted(cnt.items(),key=str))
for mods in ((2,1,1),(4,1,1),(4,2,1),(4,4,1),(4,2,4),(4,4,4),(4,2,16),(4,4,16),(4,8,16),(4,16,16),(8,16,16)):
    res,un,n=table(*mods)
    print('b mod %d, c mod %d, d mod %d: %d of %d classes linear (share %.4f, %d starts)'%(*mods,len(res),len(res)+len(un),len(res)/(len(res)+len(un)),n))
    if mods in ((4,2,1),(4,2,4)):
        forms=collections.defaultdict(list)
        for k,r in res.items(): forms[show(r)].append(k)
        for f,ks in sorted(forms.items(),key=lambda x:x[1]): print('    ',ks,f)
        print('     not linear:',un)
res,un,n=table(4,4,4,1)
forms=collections.defaultdict(list)
for k,r in res.items(): forms[show(r)].append(k)
print('odd b, (b,c,d) mod 4: linear',len(res),'not',len(un))
for f,ks in sorted(forms.items(),key=lambda x:x[1]): print('    ',ks,f)
print('     not linear (c mod 4, d mod 4):',sorted(set((k[1],k[2]) for k in un)))
res,un,n=table(4,16,16,1); sl=collections.Counter(tuple(tuple(co[:3]) for co in r) for r in res.values()); print('odd b at (4,16,16): linear',len(res),'of',len(res)+len(un),'; distinct slope patterns',len(sl))
