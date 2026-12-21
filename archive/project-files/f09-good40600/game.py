import sys
from collections import deque
# table 32883
T={(0,0):(1,1,1),(0,1):(0,1,0),(1,0):(1,-1,2),(1,1):(0,1,4),(2,0):(0,-1,3),(2,1):(0,-1,1),
   (3,0):(1,-1,0),(3,1):(1,-1,5),(4,0):(1,1,0),(4,1):(0,-1,5),(5,0):(1,-1,2),(5,1):None}
def runs(w):
    # w: tuple of cells, w[0] is leftmost; strip leading zeros
    out=[];i=0
    while i<len(w):
        j=i
        while j+1<len(w) and w[j+1]!=w[j]: j+=1
        out.append(j-i+1); i=j+1
    return out
def ret(w,q):
    """head arrives on last cell of region w (list, index 0 = leftmost; implicit 0s further left) in state q.
    returns ('exit', new w, exit state) or ('bad',) or ('halt',)"""
    w=list(w); h=len(w)-1; off=0
    for _ in range(100000):
        b=w[h]
        tr=T[(q,b)]
        if tr is None: return ('halt',)
        x,d,q2=tr
        w[h]=x; h+=d; q=q2
        if h<0: w.insert(0,0); h=0
        if h==len(w): 
            # strip leading zeros
            k=0
            while k<len(w) and w[k]==0: k+=1
            return ('exit',tuple(w[k:]),q)
        # bad check: head on leftmost 1 with all zeros left, state A/B
        if q<=1 and w[h]==1 and all(v==0 for v in w[:h]): return ('bad',)
    return ('loop',)
def alt(n,start):
    return [ (start+i)%2 for i in range(n)]
r0=int(sys.argv[1]); r1=int(sys.argv[2])
w0=tuple(alt(r0,1)+alt(r1,1-((r0-1)%2) ^ 1 if False else (r0%2==0 and 0 or 1)))
# build: r0 starts with 1; r1 starts with same value as r0's last (doubled)
last=(1+(r0-1))%2
w0=tuple(alt(r0,1)+alt(r1,last))
print(runs(w0))
seen={w0:None}; dq=deque([w0])
while dq:
    w=dq.popleft()
    for q in (0,1,2,3,5):
        r=ret(w,q)
        if r[0]=='bad':
            path=[(w,q)]
            x=w
            while seen[x] is not None:
                p,pq,eq=seen[x]; path.append((p,pq)); x=p
            for (x,qq) in reversed(path): print(runs(x),'ABCDEF'[qq])
            sys.exit()
        if r[0]=='exit':
            nw=r[1]
            if len(nw)>r0+r1+6: continue
            if nw not in seen: seen[nw]=(w,q,r[2]); dq.append(nw)
print('no bad', len(seen))
