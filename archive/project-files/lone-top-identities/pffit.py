import sys; sys.path.insert(0,'.')
from logs import L
from law import runs, ulist
from fitlin import fit
n=34; Np=69; X=4**Np
U=ulist(n,40)
def lists(k):
    R=dict((nn,Js) for nn,Js in runs(L[k-1]))
    return R
rowsA={};rowsB={}
for k in range(60,170,8):
    R=lists(k)
    if Np not in R or n not in R: continue
    m=len(R[n])-1
    us=[X-J for J in R[Np]]
    d=rowsA if (k-60)%16==0 else rowsB
    d[k]=(m,us)
for name,d in (('A',rowsA),('B',rowsB)):
    print(name, {k:(m,len(us)) for k,(m,us) in d.items()})
    for i in range(4):
        rows=[(U[m-1],m,us[i]) for k,(m,us) in sorted(d.items()) if len(us)>i+1 and us[i]<X//2]
        if len(rows)<4: continue
        for bn,basis in (('u,1,3^m',lambda r:[r[0],1,3**r[1]]),('u,1,3^m,m3^m',lambda r:[r[0],1,3**r[1],r[1]*3**r[1]]),('u,1,(-3)^m',lambda r:[r[0],1,(-3)**r[1]])):
            nb=len(basis(rows[0]))
            if len(rows)<=nb: continue
            sol,res=fit(rows,basis,nb)
            print(' entry',i+1,bn,'resid',[float(x) for x in res], 'coef',[float(s) for s in sol])
