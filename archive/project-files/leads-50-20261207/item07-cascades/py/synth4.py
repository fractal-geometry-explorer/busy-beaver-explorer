import sys, collections
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
def run(m, W, k, q, nanom=8, maxev=6000):
    st=(list(W),k,q,None,[],0); na=0
    for e in range(maxev):
        W,k,q,g,rest,n=st
        Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
        J=Ja if Jc is None else min(Ja,Jc)
        if J==Ja:
            na+=1
            if na>nanom: return 'ok'
        st=jump(st,J)
        r=transient(m,st,10**9)
        if r[0]!='OK': return r[0]
        st=r[1]
    return 'long'
m=sys.argv[1]
for B in range(int(sys.argv[2]),int(sys.argv[3])):
  for shape in ('1','x1'):
    W=[2*B+2] if shape=='1' else [2*B,1]
    bad=[]
    for k in range(1,B+1):
        for q in range(0,1<<(k-1)):
            r=run(m,W,k,q)
            if r!='ok': bad.append((k,q,r))
    print(B,shape,len(bad),[(k,q,bin((1<<(k-1))+q)) for k,q,r in bad if r=="HALT"][:12],[r for r in bad if r[2]!="HALT"][:3],flush=True)
