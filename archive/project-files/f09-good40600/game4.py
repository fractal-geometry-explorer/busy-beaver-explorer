"""Level-2 game for Good (table of 32883, start D frame).
Region = runs left of the 2nd guard (a run >= G at index >= 1); runs >= G abstracted to ('L', len mod 4).
Moves: in-phase return across the 2nd guard (deterministic; each long run concretized as its least length >= G of
its residue or as a large one), or the adversary erodes the 2nd guard: region + remnant (1..G-1 cells of it) +
up to J short runs + a new guard."""
import sys, itertools
from collections import deque
T={(0,0):(1,1,1),(0,1):(0,1,0),(1,0):(1,-1,2),(1,1):(0,1,4),(2,0):(0,-1,3),(2,1):(0,-1,1),
   (3,0):(1,-1,0),(3,1):(1,-1,5),(4,0):(1,1,0),(4,1):(0,-1,5),(5,0):(1,-1,2),(5,1):None}
G=int(sys.argv[1]); J=int(sys.argv[2]); MAXS=int(sys.argv[3]); MAXSHORT=int(sys.argv[4]); TA=int(sys.argv[6]); NICE=int(sys.argv[7])
LL=80; BIG=40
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
def absr(x): return ('L',x%4) if x>=TA else x
def minrep(c): return TA+((c[1]-TA)%4)
def bigrep(c): return TA+BIG+((c[1]-TA-BIG)%4)
def isg(x): return isinstance(x,tuple) or x>=G
def cut(runs):
    """abstract region left of the 2nd guard; None if fewer than 2 guards"""
    cnt=0
    for i,x in enumerate(runs):
        if i>=1 and x>=G:
            cnt+=1
            if cnt==2: return tuple(absr(y) for y in runs[:i])
    return None
def nice(reg):
    # blocks of short runs (< G) between guards after r0: allowed (), (s), (a,1)
    blk=[]; blocks=[]
    for x in reg[1:]:
        if isg(x): blocks.append(tuple(blk)); blk=[]
        else: blk.append(x)
    blocks.append(tuple(blk))
    for i,b in enumerate(blocks):
        if len(b)<=1: continue
        if len(b)==2 and b[1]==1: continue
        return False
    return True
def concretes(reg):
    opts=[]
    for x in reg:
        opts.append([minrep(x),bigrep(x)] if isinstance(x,tuple) else [x])
    return itertools.product(*opts)
def ret(conc):
    w=[0]*(600)+cells(list(conc)+[LL])
    start=len(w)-20; h=start; q=1 if w[h]==0 else 2
    n=0
    while True:
        n+=1
        b=w[h]; tr=T[(q,b)]
        if tr is None: return ('halt',)
        x,d,q2=tr; w[h]=x; h+=d; q=q2
        if h>start: break
        if h<3: return ('edge',)
        if q<=1 and w[h]==1 and not any(w[:h]): return ('BAD',)
    rs=runs_of(w[:start-30])
    return ('ok',rs)
def appends(reg):
    out=[]
    for rem in range(1,G):
        for j in range(J+1 if not (NICE and reg and not isg(reg[-1])) else 1):
            for blk in itertools.product(range(1,G),repeat=j):
                out.append(reg+(rem,)+blk)
    return out
def nshort(reg): return sum(1 for x in reg[1:] if not isg(x))
def succ(reg):
    res=[]
    for conc in concretes(reg):
        r=ret(conc)
        if r[0]=='BAD': return 'BAD',conc
        if r[0]!='ok': continue
        rs=r[1]
        c=cut(rs)
        if c is None:
            # fewer than 2 guards: the run list ends inside the old 2nd guard, which is now a guard; adversary appends
            base=tuple(absr(y) for y in rs)
            for a in appends(base): res.append(('forced',a))
        else: res.append(('ret',c))
    for a in appends(reg): res.append(('app',a))
    return 'ok',res
start=tuple(absr(int(x)) for x in sys.argv[5].split(','))
seen={start:None}; dq=deque([start]); bad=None
while dq and len(seen)<MAXS:
    reg=dq.popleft()
    st,res=succ(reg)
    if st=='BAD': bad=(reg,res); break
    for mv,nr in res:
        if nshort(nr)>MAXSHORT: continue
        if NICE and mv!='ret' and not nice(nr): continue
        if NICE and mv=='ret' and not nice(nr): print('NOT NICE after ret', reg, '->', nr); continue
        if nr not in seen: seen[nr]=(reg,mv); dq.append(nr)
print('G',G,'J',J,'states',len(seen),'queue',len(dq),'BAD' if bad else 'no bad')
if bad:
    x=bad[0]; path=[x]
    while seen[x] is not None: x=seen[x][0]; path.append(x)
    for p in reversed(path): print(p, seen[p][1] if seen[p] else '')
    print('concrete',bad[1])
