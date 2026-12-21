import sys, math
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
m=sys.argv[1]; N=int(sys.argv[2])
st=from_blank(m)
def V(k,q): return (1<<(k-1))+q
def lg(x): return math.log2(x) if x>0 else -1
rows=[]
for e in range(N):
    W,k,q,g,rest,n=st
    Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
    J=Ja if Jc is None else min(Ja,Jc)
    kind='A' if J==Ja else 'C'
    if kind=='A':
        w=sum(W)+len(W)-1; B=(w-2)//2
        Y=V(k,q); NN=Nphi(W); delta=(2**B-1-NN)
        pend = g is not None
        Vn=Y+J  # value at anomaly if no overflow pending
        print(f"B'={B} k={k} pend={pend} log2Y={lg(Y):.1f} log2deficit={lg(delta):.1f} margin={lg(Y)-lg(delta/2):.1f}  Vn-2^(B-1)={lg(Vn-2**(B-1)):.1f} 2^B-Vn={lg(2**B-Vn):.1f}")
    st=jump(st,J)
    r=transient(m,st,10**11)
    if r[0]!='OK': print("transient",r[0]); break
    st=r[1]
