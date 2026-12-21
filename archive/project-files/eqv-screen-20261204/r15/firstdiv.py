import collections
from couple import X, Y
start=('', '', '10', 5, 1)
par={start:None}; Q=collections.deque([start]); n=0
while Q and n<400:
    s=Q.popleft(); n+=1; P,w,u,q,d=s
    for r in (0,1):
        a=X.T(P,r); b=Y.entry(w,u,q,(r+d)%2)
        if not isinstance(a,tuple) or len(b)!=4: continue
        P2,dd=a; q2,w2,u2,c=b; t=(P2,w2,u2,q2,(3*d+c-dd)//2)
        if t in par: continue
        par[t]=(s,r); Q.append(t)
        ok=lambda z: z[4]==1 and (z[0]==z[1] or (z[0]=='' and z[1]=='1'))
        if ok(s) and not ok(t):
            print('diverge:',s,'parity',r,'->',t,' X entry',a,' Y entry',b)
