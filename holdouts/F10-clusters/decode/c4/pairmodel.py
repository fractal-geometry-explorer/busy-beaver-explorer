# pair-level model of C4 with clean-prefix statistics
import sys
from visits import pairs,nextvisit
INF=9
def trip(P):
    i=0
    while True:
        if i==len(P): P.append([0,INF])
        n,z=P[i]
        if n%2==0:
            P[i][0]+=3
            if z!=INF:
                P[i][1]-=1
                if P[i][1]==0:
                    P[i][0]+=P[i+1][0];P[i][1]=P[i+1][1];del P[i+1]
            return i
        if z==2: i+=1;continue
        if z==1:
            if P[i+1][0]==1:
                P[i][1]=2; P[i+1][1]=(P[i+1][1]+1) if P[i+1][1]!=INF else INF; P.insert(i+1,[1,1]); 
                # (n,1)(1,z') -> (n,2)(1,1+z')  : undo the insert
                del P[i+1]
            else:
                P[i][1]=2;P[i+1][0]-=1;P.insert(i+1,[1,1])
            return i
        # z>=3 (or INF)
        if z==3:
            P[i][1]=2;P[i+1][0]+=3
        else:
            P[i][1]=2;P.insert(i+1,[3,INF if z==INF else z-3])
        return i
def cells(P):
    c=[]
    for n,z in P: c+=[1]*n+[0]*(0 if z==INF else z)
    return c
def visit_step(P):
    """P: pairs at a visit (tape 0 P). normal shape (n1,2)(1,2)(n2,z).. -> k=n1, R=(n2+5,z)...; returns new P and info"""
    assert P[0][1]==2 and P[1]==[1,2] and P[0][0]%2==1, P[:4]
    k=P[0][0]; R=[[P[2][0]+5,P[2][1]]]+[list(x) for x in P[3:]]
    T=(k+1)//2; deep=0
    for _ in range(T):
        d=trip(R); deep=max(deep,d)
    return R,T,deep
def clean_len(P):
    """number of leading blocks n_1..n_L odd with (1,2) separators: pairs (n,2)(1,2)(n,2)(1,2)..."""
    L=0;i=0
    while i+1<len(P) and P[i][0]%2==1 and P[i][1]==2 and P[i+1]==[1,2]: L+=1;i+=2
    return L
if __name__=="__main__":
    N=int(sys.argv[1]); chk=int(sys.argv[2]) if len(sys.argv)>2 else 300
    cur=[0]+[1]*11+[0,0]+[1]*3
    for v in range(4,60): cur=nextvisit(cur)
    P=[list(x) for x in pairs(cur[1:])]; v=60
    while v<N:
        Lc=clean_len(P); blocks=[P[2*j][0] for j in range(Lc)]
        w=[j+1+(n-1)/6 for j,n in enumerate(blocks)]
        ccur=cur if v<chk else None
        P2,T,deep=visit_step(P)
        if v%max(1,N//60)==0 or v<70:
            print(v,'n1',P[0][0],'Lc',Lc,'w1 %.1f minw %.1f argmin %d'%(w[0],min(w),w.index(min(w))+1),'T',T,'left',T-3*(Lc-1),'deep',deep,'npairs',len(P),'tail',' '.join(f'{a}' if z==2 else f'{a}_{z}' for a,z in P[2*Lc:])[:70])
        if v<chk:
            cur=nextvisit(cur); assert [tuple(x) for x in P2]==pairs(cur[1:]),(v,P2[:6],pairs(cur[1:])[:6])
        P=P2;v+=1
    print('checked against cells to visit',min(chk,N))
