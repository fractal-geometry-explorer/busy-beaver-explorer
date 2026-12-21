import sys, math
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
m=sys.argv[1]; N=int(sys.argv[2])
st=from_blank(m); cur=None
for e in range(N):
    W,k,q,g,rest,n=st
    Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
    J=Ja if Jc is None else min(Ja,Jc)
    kind='A' if J==Ja else 'C'
    st=jump(st,J)
    W,k,q,g,rest,n=st
    w=sum(W)+len(W)-1
    if kind=='A':
        if cur: print(cur)
        a,P=comp(k,q)
        cur=dict(B=(w-2)//2,k=k,a=a,sh=('1' if len(W)==1 else 'x1'),P=P[:5],C=[])
    else:
        a,P=comp(k,q); cur['C'].append((g,len(P),(w-2)//2))
    r=transient(m,st,10**11)
    if r[0]!='OK': print("transient",r[0]); break
    st=r[1]
    W,k,q,g,rest,n=st
    if kind=='A': cur['g0']=g; cur['B0']=(sum(W)+len(W)-3)//2; cur['k0']=k
    if g is None and not rest and cur and 'kend' not in cur:
        w=sum(W)+len(W)-1; cur['kend']=k; cur['q']=q; cur['Bnew']=(w-2)//2
