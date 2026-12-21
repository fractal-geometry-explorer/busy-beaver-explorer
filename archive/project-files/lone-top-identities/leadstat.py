import sys; sys.path.insert(0,'.')
from ev import *
from collections import Counter
K=int(sys.argv[1]); W=W1(); C=Counter(); ex=[]
for k in range(1,K+1):
    lg=derive_log(W)
    for idx,(kind,b,a,info) in enumerate(lg):
        if kind!='tail': continue
        N=a[0]
        # next non-inc/gap event(s)
        nxt=[e for e in lg[idx+1:] if e[0] not in('inc','gap')][:2]
        if not nxt: continue
        e=nxt[0]
        if e[0]=='odd':
            land = e[2][1]==0 and len(nxt)>1 and nxt[1][0]=='over'
            yodd = e[1][1]
            C[('odd',N,'exact' if land and yodd==N else 'other')]+=1
            if not(land and yodd==N): ex.append((k,N,'odd',yodd if yodd<10**9 else 'e%d'%len(str(yodd)), nxt[1][0] if len(nxt)>1 else None))
        elif e[0]=='over':
            J=e[3][1]
            C[('over',N,'2N+17' if J==2*N+17 else 'J=%s'%(J if J<10**6 else 'big'))]+=1
            if J!=2*N+17: ex.append((k,N,'over',J if J<10**9 else 'e%d'%len(str(J))))
        else: C[(e[0],N)]+=1
    W,_=predict(W)
for c in sorted(C.items(),key=str): print(c)
print(ex[:80])
