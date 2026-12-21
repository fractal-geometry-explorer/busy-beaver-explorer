import sys, math
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
def lg(x):
    if x<=0: return float("-inf")
    b=x.bit_length(); return b-53+math.log2(x>>(b-53)) if b>60 else math.log2(x)
m=sys.argv[1]; N=int(sys.argv[2])
st=from_blank(m); cur=None; tA=None
for e in range(N):
    W,k,q,g,rest,n=st
    Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
    J=Ja if Jc is None else min(Ja,Jc)
    kind='A' if J==Ja else 'C'
    st=jump(st,J)
    W,k,q,g,rest,n=st
    w=sum(W)+len(W)-1
    if kind=='A':
        if cur:
            cur['epoch']=lg(n-tA); cur['margin']=cur['epoch']-cur.get('casc',0)
            print(' '.join(f'{x}={round(y,1) if isinstance(y,float) else y}' for x,y in cur.items()))
        a,P=comp(k,q); tA=n
        cur=dict(B=(w-2)//2,k=k,a=a,ones=bin(q).count('1')+1,pend=g is not None)
    else:
        cur['casc']=lg(n-tA); cur['nc']=cur.get('nc',0)+1
    r=transient(m,st,10**11)
    if r[0]!='OK': print("transient",r[0]); break
    st=r[1]
    W,k,q,g,rest,n=st
    if g is None and not rest and cur and 'kend' not in cur:
        w=sum(W)+len(W)-1; cur['kend']=k; cur['qend']=q.bit_length(); cur['Bnew']=(w-2)//2
