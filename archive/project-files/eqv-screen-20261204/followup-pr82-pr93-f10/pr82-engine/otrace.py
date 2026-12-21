import sys
from rules import *
def show(rname,n,m,k,b,every=1,maxs=400):
    lX,mX,rX,lY,mY,rY,ov=RULES[rname](n,m,k,b)
    lbase=[0]*8; rbase=[0]*8
    ANCHOR_L[0]=(ov=='rzero')
    X=mat(lbase,lX,mX,rX,rbase)
    t,h,q=Oopt(X[0],X[1],{'R':('E',1,0,0),'L':('B',1,1,0),'J':('C',1,1,0)}[mX])
    Y=mat(lbase,lY,mY,rY,rbase); ty,hy,qy=Oopt(Y[0],Y[1],{'R':('E',1,0,0),'L':('B',1,1,0),'J':('C',1,1,0)}[mY])
    lo=min(i for i in range(len(t)) if t[i] or ty[i] or i==h)-2; hi=max(i for i in range(len(t)) if t[i] or ty[i] or i==h)+3
    for s in range(maxs):
        if s%every==0: print('%4d'%s, ''.join((q.lower() if i==h else '.1'[t[i]]) for i in range(lo,hi)))
        if t==ty and h==hy and q==qy: print('REACHED',s); return
        tr=OSRC[(q,t[h])]
        if tr is None: print('HALT'); return
        t[h]=tr[0]; h+=tr[1]; q=tr[2]
show(sys.argv[1],*map(int,sys.argv[2:6]))
