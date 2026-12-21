import sys, math
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
def lg(x):
    if x<=0: return float("-inf")
    b=x.bit_length(); return b-53+math.log2(x>>(b-53)) if b>60 else math.log2(x)
m=sys.argv[1]; N=int(sys.argv[2])
st=from_blank(m)
mins={}
def check(st,tag):
    W,k,q,g,rest,n=st
    if g is None: return
    w=sum(W)+len(W)-1; B=(w-2)//2
    V=(1<<(k-1))+q; R=Nphi(W)//2
    if g%3==1:
        K=k+(g-1)//3+sum((h+1)//3 for h in rest)+2
        T=(1<<(K-2))-V
        d=R-T
        key=('mode1',tag)
        val=lg(R)-lg(T) if T>0 else 999
        if d<=0: print("VIOLATION",tag,B,k,g,K,lg(R),lg(T), d)
        if key not in mins or val<mins[key][0]: mins[key]=(val,B,K,d if abs(d)<10**6 else 'big')
for e in range(N):
    W,k,q,g,rest,n=st
    check(st,'after')
    Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
    J=Ja if Jc is None else min(Ja,Jc)
    st=jump(st,J)
    r=transient(m,st,10**11)
    if r[0]!='OK': print("transient",r[0]); break
    st=r[1]
print(mins)
