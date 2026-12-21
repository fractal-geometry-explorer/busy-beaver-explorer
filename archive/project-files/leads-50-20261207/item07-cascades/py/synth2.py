import sys, collections
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py')
from hyb import *
def epoch(m, W, k, q, maxev=400):
    st=(list(W),k,q,None,[],0); first=True
    for e in range(maxev):
        W,k,q,g,rest,n=st
        Ja=Nphi(W)//2; Jc=jcoll(k,q,g)
        J=Ja if Jc is None else min(Ja,Jc)
        kind='A' if J==Ja else 'C'
        if kind=='A' and not first:
            st=jump(st,J); W,k,q,g,rest,n=st
            w=sum(W)+len(W)-1
            return ('lost' if g is not None or rest else 'won'), W, k, q, (w-2)//2
        first=False
        st=jump(st,J)
        r=transient(m,st,10**8)
        if r[0]!='OK': return (r[0],)
        st=r[1]
    return ('long',)
m=sys.argv[1]
for B in range(int(sys.argv[2]),int(sys.argv[3])):
  for shape in ('1','x1'):
    W=[2*B+2] if shape=='1' else [2*B,1]
    stat=collections.Counter(); danger=[]
    for k in range(1,B+1):
        for q in range(0,1<<(k-1)):
            if shape=='1' and k==B and q==0: continue
            r=epoch(m,W,k,q)
            if r[0]!='won': stat[r[0]]+=1; continue
            _,W2,k2,q2,B2=r
            sh2='1' if len(W2)==1 else 'x1' if len(W2)==2 and W2[1]==1 else 'other'
            stat[(sh2,k2-B2)]+=1
            if sh2=='1' and k2==B2 and q2==0: danger.append((k,q))
    print(B,shape,dict(stat),'-> next is the bad power of two from',danger[:10],len(danger))
