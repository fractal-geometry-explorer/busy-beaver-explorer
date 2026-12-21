import sys
from collections import deque
T={(0,0):(1,1,1),(0,1):(0,1,0),(1,0):(1,-1,2),(1,1):(0,1,4),(2,0):(0,-1,3),(2,1):(0,-1,1),
   (3,0):(1,-1,0),(3,1):(1,-1,5),(4,0):(1,1,0),(4,1):(0,-1,5),(5,0):(1,-1,2),(5,1):None}
def runs(w):
    out=[];i=0
    while i<len(w):
        j=i
        while j+1<len(w) and w[j+1]!=w[j]: j+=1
        out.append(j-i+1); i=j+1
    return out
def ret(w,q):
    w=list(w) or [0]; h=len(w)-1; n=0
    while True:
        n+=1
        b=w[h]; tr=T[(q,b)]
        if tr is None: return ('halt',)
        x,d,q2=tr; w[h]=x; h+=d; q=q2
        if h<0: w.insert(0,0); h=0
        if h==len(w):
            k=0
            while k<len(w) and w[k]==0: k+=1
            return ('exit',tuple(w[k:]),q,n)
def alt(n,s): return [(s+i)%2 for i in range(n)]
L=tuple(int(c) for c in sys.argv[1]); Lp=tuple(int(c) for c in sys.argv[2]); maxlen=int(sys.argv[3]); maxn=int(sys.argv[4])
start=(L,Lp); seen={start:None}; dq=deque([start])
while dq and len(seen)<maxn:
    p=dq.popleft()
    for q in (0,1,2,3,5):
        a=ret(p[0],q); b=ret(p[1],q)
        if a[0]!=b[0] or (a[0]=='exit' and a[2]!=b[2]):
            print('DISTINGUISHED by',('ABCDEF'[q]),a[:1]+a[2:3],b[:1]+b[2:3])
            path=[]; x=p
            while x is not None:
                path.append(x); x=seen[x][0] if seen[x] else None
            for x in reversed(path): print(runs(x[0]),runs(x[1]), seen[x][1] if seen[x] else '')
            sys.exit()
        if a[0]=='exit':
            np_=(a[1],b[1])
            if len(a[1])>maxlen: continue
            if np_ not in seen: seen[np_]=(p,'ABCDEF'[q]); dq.append(np_)
print('not distinguished; pairs',len(seen))
