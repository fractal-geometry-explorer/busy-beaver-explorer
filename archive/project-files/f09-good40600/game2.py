import sys
from collections import deque
T={(0,0):(1,1,1),(0,1):(0,1,0),(1,0):(1,-1,2),(1,1):(0,1,4),(2,0):(0,-1,3),(2,1):(0,-1,1),
   (3,0):(1,-1,0),(3,1):(1,-1,5),(4,0):(1,1,0),(4,1):(0,-1,5),(5,0):(1,-1,2),(5,1):None}
G=8; LL=60
def runs_of(w):
    out=[];i=0
    while i<len(w) and w[i]==0: i+=1
    while i<len(w):
        j=i
        while j+1<len(w) and w[j+1]!=w[j]: j+=1
        out.append(j-i+1); i=j+1
    return out
def cells(runs):
    out=[]
    for i,n in enumerate(runs):
        b = out[-1] if i else 1
        for j in range(n): out.append(b^(j&1))
    return out
def region_of(runs, level):
    # runs left of the level-th guard (guard = run >= G at index >= 1); returns (region runs, found)
    cnt=0
    for i,x in enumerate(runs):
        if i>=1 and x>=G:
            cnt+=1
            if cnt==level: return tuple(runs[:i]), True
    return tuple(runs), False
def ret(region):
    w=[0]*400+cells(list(region)+[LL])
    start=len(w)-20; h=start; q=1 if w[h]==0 else 2
    while True:
        b=w[h]; tr=T[(q,b)]
        if tr is None: return ('halt',)
        x,d,q2=tr; w[h]=x; h+=d; q=q2
        if h>start: break
        if h<3: return ('edge',)
        if q<=1 and w[h]==1 and not any(w[:h]): return ('BAD',)
    return ('ok', runs_of(w[:start-25]))
level=int(sys.argv[1]); maxstates=int(sys.argv[2]); r0=int(sys.argv[3]); L1=int(sys.argv[4])
start_runs=[r0]+[L1]*(level-1) if level>1 else [r0]
start=tuple(start_runs)
seen={start:None}; dq=deque([start]); found=None
while dq and len(seen)<maxstates:
    reg=dq.popleft()
    moves=[('ret',)]
    for rem in range(1,G):
        moves.append(('app',(rem,)))
        for s in range(1,G): moves.append(('app',(rem,s)))
    for mv in moves:
        if mv[0]=='ret':
            r=ret(reg)
            if r[0]=='BAD': found=(reg,mv); break
            if r[0]!='ok': continue
            nr,ok=region_of(r[1],level)
            if not ok: continue
        else:
            nr,ok=region_of(list(reg)+list(mv[1])+[LL],level)
            nr=tuple(nr)
        if sum(nr)>r0+level*L1+60: continue
        if nr not in seen: seen[nr]=(reg,mv); dq.append(nr)
    if found: break
print('states',len(seen),'found',found is not None)
if found:
    x=found[0]; path=[found]
    while seen[x] is not None: path.append(seen[x]); x=seen[x][0]
    for p in reversed(path): print(p)
