import sys; sys.path.insert(0,'.')
from ev import *
from law import runs, ulist
from fractions import Fraction as F
K=int(sys.argv[1]); N0=int(sys.argv[2]); nl=int(sys.argv[3])   # N of reads, n of lower level A
W=W1()
rows=[]
for k in range(1,K+1):
    lg=derive_log(W)
    R=runs(lg); low=[Js for n,Js in R if n==nl]
    for idx,(kind,b,a,info) in enumerate(lg):
        if kind=='tail' and a[0]==N0:
            nx=[e for e in lg[idx+1:] if e[0] not in('inc','gap')]
            if nx and nx[0][0]=='odd' and low:
                m=len(low[0])-1   # law entries (last is fill)
                u=ulist(nl,m+2)
                yo=nx[0][1][1]-N0
                rows.append((k,m,yo,u))
    W,_=predict(W)
for k,m,yo,u in rows:
    print(k,'m',m,'(yodd-N)/4^%d:'%nl, float(F(yo,4**nl)), ' / u_m', float(F(yo,4**nl*u[m-1])), float(F(yo,4**nl*u[m])))
