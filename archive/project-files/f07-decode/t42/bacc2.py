"""Generic run-crossing accelerator (exact). Tape = two stacks of runs (word nearest-first, count); head reads R top.
A run of n>=2 copies of a word is crossed in one go when one copy, entered at its near edge in state s, is left at its
far edge in state s without the head ever stepping back out of the near edge: then every copy does the same."""
import sys
M=sys.argv[1] if len(sys.argv)>1 and '_' in sys.argv[1] else "1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"
T={}
for i,s in enumerate(M.split('_')):
    for r in range(2):
        c=s[3*r:3*r+3]
        T[(i,r)]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,'ABCDEF'.index(c[2]))

class Stack:
    __slots__=('r','np')
    def __init__(s): s.r=[]; s.np=0      # np = single cells pushed since the last compression
    def pop(s):
        if not s.r: return 0
        e=s.r[-1]; w,n=e
        if n==1: s.r.pop()
        else: e[1]=n-1
        if len(w)==1: return w[0]
        for b in reversed(w[1:]): s.push(b)
        return w[0]
    def push(s,b):
        s.r.append([(b,),1]); s.np+=1
    def pushrun(s,w,n):
        if s.r and s.r[-1][0]==w: s.r[-1][1]+=n
        else: s.r.append([w,n])
    def rawtop(s, limit):
        m=0; r=s.r
        while m<len(r) and m<limit and len(r[-1-m][0])==1 and r[-1-m][1]==1: m+=1
        return m

CACHE={}
def cross(w,st,side):
    """side=+1: word on the right of the head (index grows with moves right); side=-1: on the left. The head enters
    at w[0] in state st. Returns (w', steps) if it leaves past w[-1] in state st without stepping back before w[0]."""
    key=(w,st,side)
    r=CACHE.get(key,0)
    if r!=0: return r
    cells=list(w); p=0; s=st; k=0; res=None; L=len(cells)
    while k<20000:
        if p<0: break
        if p>=L:
            if s==st: res=(tuple(cells),k)
            break
        tr=T[(s,cells[p])]
        if tr is None: break
        cells[p]=tr[0]; p+=tr[1]*side; s=tr[2]; k+=1
    CACHE[key]=res
    return res

def periodic_compress(S, maxp=400, minrep=3):
    """Compress the raw cells on top of S into a run if they are periodic."""
    S.np=0
    m=S.rawtop(4000)
    if m<2*minrep: return
    cells=[S.r[-1-i][0][0] for i in range(m)]     # nearest first
    best=None
    for P in range(2, min(maxp, m//minrep)+1):
        n=1
        while (n+1)*P<=m and cells[n*P:(n+1)*P]==cells[:P]: n+=1
        if n>=minrep and (best is None or n*P>best[0]*best[1]+P): best=(n,P)
    if best:
        n,P=best
        w=tuple(cells[:P])
        del S.r[len(S.r)-n*P:]
        S.pushrun(w,n)
def rotations_try(S, st, side):
    """Top of S is a run (w,n), n>=2. Try crossing it, possibly after rotating the word. Returns (steps, cells moved)."""
    w,n=S.r[-1]
    for r in range(len(w)):
        rw=w[r:]+w[:r]
        res=cross(rw,st,side)
        if res and r==0:
            return res,0
        if res:
            # rewrite (w)^n = w[:r] (rw)^(n-1) w[r:]  (nearest first); only worth it if n>=3
            if n<3: return None
            S.r.pop()
            if w[r:]:
                S.r.append([w[r:],1])     # multi-cell chunk as one entry (popped cell by cell later)
            S.r.append([rw,n-1])
            for b in reversed(w[:r]): S.push(b)
            return None   # the head must first step over w[:r]; the run is now in crossable phase
    return None

def run(maxsteps, report=None, compress_every=64):
    L=Stack(); R=Stack(); st=0; t=0; macros=0; pos=0; it=0
    while t<maxsteps:
        it+=1
        # try crossing a run on the right
        if R.r and R.r[-1][1]>=2:
            x=rotations_try(R,st,+1)
            if x:
                (w2,k),_=x; w,n=R.r.pop()
                L.pushrun(tuple(reversed(w2)),n); t+=n*k; pos+=n*len(w); macros+=1; continue
        r=R.pop(); tr=T[(st,r)]
        if tr is None: return ('HALT',t,L,R,st,macros)
        wr,d,ns=tr
        if d==1:
            L.push(wr); st=ns; t+=1; pos+=1
            if L.np>=compress_every: periodic_compress(L)
        else:
            # moving left: maybe cross a run on the left
            R.push(wr); st=ns; t+=1; pos-=1
            if R.np>=compress_every: periodic_compress(R)
            if L.r and L.r[-1][1]>=2:
                x=rotations_try(L,st,-1)
                if x:
                    (w2,k),_=x; w,n=L.r.pop()
                    # head now stands left of the run, reading the next cell of L
                    R.pushrun(tuple(reversed(w2)),n); t+=n*k; pos-=n*len(w); macros+=1
            R.push(L.pop())
    return ('MAX',t,L,R,st,macros)
