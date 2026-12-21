import sys, math
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
m=sys.argv[1]; N=int(sys.argv[2])
st=from_blank(m)
best=None; cnt=0
for e in range(N):
    W,k,q,g,rest,n=st
    if g is not None and g%3==1:
        V=(1<<(k-1))+q
        K=k+(g-1)//3+2+sum((h+1)//3 for h in rest)
        slack=Nphi(W)-((1<<(K-1))-2*V)
        cnt+=1
        if best is None or slack<best[0]: best=(slack,e,k,g,len(rest),K,(sum(W)+len(W)-3)//2)
    Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
    J=Ja if Jc is None else min(Ja,Jc)
    st=jump(st,J)
    r=transient(m,st,10**11)
    if r[0]!='OK': print("transient",r[0]); break
    st=r[1]
print(cnt,best)
