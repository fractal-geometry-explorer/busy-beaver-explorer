from bstep1re import *
def wn(W):
    if len(W)<=1: return 0
    x=W[0]; return 2**((x+1)//2)*wn(W[1:])+2**((x-1)//2)
def Bw(W): return (sum(W)+len(W)-3)//2
def goodW(W):
    if not W: return False
    if len(W)==1: return W[0]%2==0 and W[0]>=2
    return W[0]%2==1 and goodW(W[1:])
def parse(a,G):
    # returns (v, klow, h, Rsum) ; h None if aligned
    v=0; k=a
    i=0
    while i<len(G) and G[i]%3==2:
        v+=2**(k-1); k+=(G[i]+1)//3; i+=1
    v+=2**(k-1)
    if i==len(G): return v,k,None,0,True
    h=G[i]; R=G[i+1:]
    ok=all(g%3==2 for g in R)
    return v,k,h,sum((g+1)//3 for g in R),ok
def J(c):
    W,a,G=c
    if not goodW(W) or a<1: return None
    v,k,h,Rs,ok=parse(a,G)
    if not ok: return None
    B=Bw(W); w=wn(W)
    if h is None:
        return 'Al' if w+2*v<=2**(B+1)-1 else None
    if h%3==0:
        Kn=k+h//3; Ks=Kn+Rs
        if w+2*v==2**B+1 and Kn+1<=B and Ks<=B: return 'A'
        if w+2*v>=2**(Ks+1)+2 and Ks<=B: return 'P0'
        return None
    if h%3==1:
        K=k+(h-1)//3+2+Rs
        if w+2*v>=2**(K-1)+1 and K<=B: return 'P1'
        return None
    return None
def bad(c):
    W,a,G=c
    return len(W)==1 and not G and 2*a+2==W[0]
