import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
m=sys.argv[1]; N=int(sys.argv[2])
st=from_blank(m)
def V(k,q): return (1<<(k-1))+q
for e in range(N):
    W,k,q,g,rest,n=st
    Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
    J=Ja if Jc is None else min(Ja,Jc)
    kind='A' if J==Ja else 'C'
    if g is None and not rest and kind=='A':
        print(f"   pre-epoch: V={V(k,q)} N/2={Nphi(W)/2} V+N/2={V(k,q)+Nphi(W)//2} Nmod2={Nphi(W)%2} J={J}")
    st=jump(st,J)
    W,k,q,g,rest,n=st
    w=sum(W)+len(W)-1
    if kind=='A':
        v=V(k,q); B=(w-2)//2
        print(f"A B={B} k={k} V={v} bin={bin(v)} W={W if len(W)<3 else W[-3:]}")
    r=transient(m,st,10**11)
    if r[0]!='OK': print("transient",r[0]); break
    st=r[1]
