import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
m=sys.argv[1]; N=int(sys.argv[2])
st=from_blank(m)
for e in range(N):
    W,k,q,g,rest,n=st
    Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
    J=Ja if Jc is None else min(Ja,Jc)
    kind='A' if J==Ja else 'C'
    st=jump(st,J)
    W,k,q,g,rest,n=st
    a,P=comp(k,q)
    w=sum(W)+len(W)-1
    if kind=='A':
        print(f"A w={w} B={(w-2)//2} a={a} k={k} g={g} rest={len(rest)} Wtail={W[-3:]} q_low={bin(q)[-24:]}")
    else:
        print(f"  C a={a} k={k} g={g} P={P[:6]} rest={rest[:4]}")
    r=transient(m,st,10**11)
    if r[0]!='OK': print("transient",r[0]); break
    st=r[1]
    W,k,q,g,rest,n=st
    if kind=='A' or True:
        print(f"    -> W tail {W[-6:]} len {len(W)} k={k} q={bin(q)[-20:]} g={g} rest={rest[:5]}")
