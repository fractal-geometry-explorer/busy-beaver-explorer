import sys, math
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
m=sys.argv[1]; N=int(sys.argv[2])
st=from_blank(m)
def V(k,q): return (1<<(k-1))+q
def lg(x):
    if x<=0: return float("-inf")
    b=x.bit_length(); return b-53+math.log2(x>>(b-53)) if b>60 else math.log2(x)
ep=None; out=[]
for e in range(N):
    W,k,q,g,rest,n=st
    Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
    J=Ja if Jc is None else min(Ja,Jc)
    kind='A' if J==Ja else 'C'
    if kind=='A' and g is None and not rest and ep is not None:
        w=sum(W)+len(W)-1; B=(w-2)//2
        Y=V(k,q); delta=2**B-1-Nphi(W)
        ep.update(Bnew=B,kY=k,lY=lg(Y),ldel=lg(delta),gap=lg(Y)-(lg(delta)-1), Vrel=Y+Ja-2**(B-1))
    st=jump(st,J)
    W,k,q,g,rest,n=st
    if kind=='A':
        w=sum(W)+len(W)-1; B=(w-2)//2
        a,P=comp(k,q)
        if ep: out.append(ep)
        ep=dict(B=B,k=k,a=a,pend=g is not None,ncoll=0,shape=('1' if len(W)==1 else 'x1' if len(W)==2 else str(len(W))), lost=(g is not None))
    else:
        ep['ncoll']+=1
    r=transient(m,st,10**11)
    if r[0]!='OK':
        print("transient",r[0], r[1] if r[0]=='HALT' else ''); break
    st=r[1]
for o in out:
    print(" ".join(f"{k}={(round(v,1) if isinstance(v,float) else v)}" for k,v in o.items()))
