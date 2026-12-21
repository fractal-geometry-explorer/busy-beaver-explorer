import collections,sys
from couple import X, Y
start=('', '', '10', 5, 1)
par={start:None}; Q=collections.deque([start]); n=0; ym={('', '10', 5):('',1)}; xm=collections.defaultdict(set)
LIM=int(sys.argv[1])
def path(s):
    out=[]
    while par[s]: s,r=par[s]; out.append(r)
    return out[::-1]
while Q and n<LIM:
    s=Q.popleft(); n+=1; P,w,u,q,d=s
    for r in (0,1):
        a=X.T(P,r); b=Y.entry(w,u,q,(r+d)%2)
        ah=not isinstance(a,tuple); bh=len(b)!=4
        if ah or bh:
            if not(ah and bh): print('HALT MISMATCH at',s,'r',r,a,b,'path parities',path(s)); 
            continue
        P2,dd=a; q2,w2,u2,c=b; t=(P2,w2,u2,q2,(3*d+c-dd)//2)
        if t in par: continue
        par[t]=(s,r); Q.append(t)
        k=(w2,u2,q2)
        if k in ym and ym[k]!=(P2,t[4]): print('NONFUNCTIONAL: Y',k,'had',ym[k],'now',(P2,t[4]),'from',s,'r',r); 
        ym.setdefault(k,(P2,t[4]))
