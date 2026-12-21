def Rof(ds):  # ds LSB-first list of (k,u,v); k=1 means d1
    r=0
    for k,u,v in reversed(ds): r=2*r+(1 if k==0 else 0)
    return r
def canon(d):
    k,u,v=d
    return v>=1 if k==0 else (u>=1 and v>=1)
def Rd(d,r): return 2*r+1 if d[0]==0 else 2*r
def ub(d,r): return d[1]+r+1 if d[0]==0 else d[1]+r
def PA(d,r,p): return canon(d) and d[2]>=Rd(d,r)+1 and ub(d,r)%2==1 and (p!=0 or ub(d,r)==1)
def PB(k,d,r,p): return canon(d) and (d[2]+d[0])%2==1 and ub(d,r)>=2**(p+k) and (not(k==0 and p==0) or d==(0,0,1))
def AllD(P,ds):
    n=len(ds)
    for i,d in enumerate(ds):
        t=ds[i+1:]
        if not P(d,Rof(t),len(t)): return False
    return True
def INV(ds,a,b,detail=False):
    if not ds: return False
    R=Rof(ds); n=len(ds); P2=2**(n+1)
    base=[a>=1,b%2==1,(a+R)%2==0,a+R+2>=P2,b+3+2*R>=P2,ds[0][2]>=R+1]
    alt=[AllD(PA,ds) and a+R+1>=P2, AllD(lambda d,r,p:PB(0,d,r,p),ds), AllD(lambda d,r,p:PB(1,d,r,p),ds) and a+R+1>=P2 and b+1+2*R>=P2]
    if detail: return base,alt
    return all(base) and any(alt)
