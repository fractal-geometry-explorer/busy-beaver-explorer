import sys, math
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
def lg(x):
    if x<=0: return float("-inf")
    b=x.bit_length(); return b-53+math.log2(x>>(b-53)) if b>60 else math.log2(x)
m=sys.argv[1]; N=int(sys.argv[2]); E0=int(sys.argv[3]) if len(sys.argv)>3 else 0
st=from_blank(m); ne=0
for e in range(N):
    W,k,q,g,rest,n=st
    Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
    J=Ja if Jc is None else min(Ja,Jc)
    kind='A' if J==Ja else 'C'
    st=jump(st,J)
    W,k,q,g,rest,n=st
    a,P=comp(k,q); w=sum(W)+len(W)-1
    if kind=='A': ne+=1
    if ne>=E0:
        print(f"{kind} J={lg(J):.1f} remainingWord={lg(Nphi(W)//2):.1f} B={(w-2)//2} k={k} a={a} P={P[:8]}{'...' if len(P)>8 else ''} g={g} rest={rest[:8]}{'...' if len(rest)>8 else ''} Wtail={W[-6:]}")
    r=transient(m,st,10**11)
    if r[0]!='OK': print("transient",r[0]); break
    st=r[1]
    W,k,q,g,rest,n=st
    if ne>=E0: print(f"   after: Wtail={W[-8:]} remainingWord={lg(Nphi(W)//2):.1f} k={k} a={comp(k,q)[0]} g={g} rest={rest[:8]}")
