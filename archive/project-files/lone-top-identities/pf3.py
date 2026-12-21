import sys; sys.path.insert(0,'.')
from ev import *
from law import runs, ulist
from fractions import Fraction as F
def collect(K,N0,nl):
    W=W1(); rows=[]
    for k in range(1,K+1):
        lg=derive_log(W)
        R=runs(lg); low=[Js for n,Js in R if n==nl]
        for idx,(kind,b,a,info) in enumerate(lg):
            if kind=='tail' and a[0]==N0:
                nx=[e for e in lg[idx+1:] if e[0] not in('inc','gap')]
                if nx and nx[0][0]=='odd' and low:
                    m=len(low[0])-1
                    rows.append((k,m,nx[0][1][1]-N0, low[0]))
        W,_=predict(W)
    return rows
if __name__=='__main__':
    K,N0,nl=map(int,sys.argv[1:4])
    for k,m,yo,Js in collect(K,N0,nl):
        u=ulist(nl,m+1)
        q=F(yo,4**nl)
        pred=F(240,19)*u[m-1]-F(11309,76)+F(364051,228)*3**m
        print(k,'m',m,'q',q if q.denominator>1 else int(q), 'pred-q', pred-q, 'lawprefix', all(4**nl-J==x for J,x in zip(Js[:m],u)))
