"""Block accelerator for 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA using the proved crossA/crossC (lean/Levels.lean)."""
import sys
import numpy as np
M="1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"
T={}
for i,s in enumerate(M.split('_')):
    for r in range(2):
        c=s[3*r:3*r+3]
        T[(i,r)]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,'ABCDEF'.index(c[2]))
def ablk(j): return (0,0)+(1,)*(6*j+1)          # nearest-first, left of head
def cblk(j): return (1,)*(6*j+1)+(0,0)
def bk(j):   return (1,1,0)+(1,0)*(3*j)          # nearest-first, right of head
WORDS={}
for j in range(0,200):
    WORDS[ablk(j)]=('A',j); WORDS[cblk(j)]=('C',j); WORDS[bk(j)]=('B',j)

class Stack:
    def __init__(s): s.r=[]          # list of [word,count]; top = end
    def pop(s):
        if not s.r: return 0
        w,n=s.r[-1]
        if len(w)==1:
            if n==1: s.r.pop()
            else: s.r[-1][1]-=1
            return w[0]
        if n==1: s.r.pop()
        else: s.r[-1][1]-=1
        for b in reversed(w[1:]): s.push(b)
        return w[0]
    def push(s,b):
        if s.r and s.r[-1][0]==(b,): s.r[-1][1]+=1
        else: s.r.append([(b,),1])
    def pushrun(s,w,n):
        if n<=0: return
        if s.r and s.r[-1][0]==w: s.r[-1][1]+=n
        else: s.r.append([w,n])
    def peek(s,k):
        out=[]
        for w,n in reversed(s.r):
            for _ in range(n):
                out.extend(w)
                if len(out)>=k: return out[:k]
        return (out+[0]*k)[:k]
    def toprun(s, kind, limit=4000):
        """Make the top of the stack a run of words of the kind if the cells allow; return (j,count) or None."""
        if s.r and len(s.r[-1][0])>1 and WORDS.get(s.r[-1][0],('?',))[0]==kind:
            return WORDS[s.r[-1][0]][1], s.r[-1][1]
        # flatten small runs from the top
        p=[]; i=len(s.r)
        while i>0:
            w,n=s.r[i-1]
            if len(w)*n + len(p) > limit: break
            if len(w)>1 and n>=3: break
            p.extend(list(w)*n); i-=1
        below = s.r[i-1] if i>0 else None
        # rotation: p is a proper suffix of the word below
        if below is not None and 0<len(p)<len(below[0]):
            w,n=below
            if tuple(w[len(w)-len(p):])==tuple(p):
                nw=tuple(p)+tuple(w[:len(w)-len(p)])
                if WORDS.get(nw,('?',))[0]==kind:
                    del s.r[i-1:]
                    for b in reversed(p): s.push(b)
                    s.pushrun(nw,n)
                    return WORDS[nw][1], n
        if not p: return None
        # parse p from the top into words of the kind
        runs=[]; k=0
        while k<len(p):
            w=read_word(p[k:],kind)
            if not w: break
            if runs and runs[-1][0]==w: runs[-1][1]+=1
            else: runs.append([w,1])
            k+=len(w)
        if not runs: return None
        rest=p[k:]
        del s.r[i:]
        if not rest and below is not None and below[0]==runs[-1][0]:
            s.r[-1][1]+=runs[-1][1]; runs.pop()
        for b in reversed(rest): s.push(b)
        for w,n in reversed(runs): s.pushrun(w,n)
        return WORDS[s.r[-1][0]][1], s.r[-1][1]
def read_word(p,kind):
    """Read one maximal word of the kind from the start of raw cells p (nearest first)."""
    n=len(p)
    if kind=='C':
        k=0
        while k<n and p[k]==1: k+=1
        if k%6==1 and k+2<=n and p[k]==0 and p[k+1]==0: return cblk((k-1)//6)
    elif kind=='A':
        if n>=3 and p[0]==0 and p[1]==0:
            k=2
            while k<n and p[k]==1: k+=1
            if k<n and (k-2)%6==1: return ablk((k-3)//6)
    elif kind=='B':
        if n>=3 and p[0]==1 and p[1]==1 and p[2]==0:
            k=3
            while k+1<n and p[k]==1 and p[k+1]==0: k+=2
            m=(k-3)//2
            if k<n and m%3==0 and p[k]==1: return bk(m//3)
    return None
def j_of(w): return WORDS[w][1]


GCACHE={}
def gcross(w,st,side):
    key=(w,st,side)
    r=GCACHE.get(key,0)
    if r!=0: return r
    cells=list(w); p=0; s=st; k=0; res=None; n=len(cells)
    while k<50000:
        if p<0: break
        if p>=n:
            if s==st: res=(tuple(cells),k)
            break
        tr=T[(s,cells[p])]
        if tr is None: break
        cells[p]=tr[0]; p+=tr[1]*side; s=tr[2]; k+=1
    GCACHE[key]=res
    return res
PMIN=6
HOOK=None
EDGE=None
JUMP=None
def compress(S, maxp=200, minrep=3, limit=6000):
    m=0; r=S.r
    while m<len(r) and m<limit and len(r[-1-m][0])==1 and r[-1-m][1]==1: m+=1
    if m<PMIN*minrep: return
    cells=[r[-1-i][0][0] for i in range(m)]
    best=None
    for P in range(PMIN, min(maxp, m//minrep)+1):
        n=1
        while (n+1)*P<=m and cells[n*P:(n+1)*P]==cells[:P]: n+=1
        if n>=minrep and (best is None or n*P>best[0]*best[1]+P): best=(n,P)
    if best:
        n,P=best
        del r[len(r)-n*P:]
        S.pushrun(tuple(cells[:P]),n)

CCACHE={}
def compress_any(S, minlen=60, maxp=200, minrep=3, limit=20000):
    r=S.r; e=0; cl=[]
    while e<len(r) and len(cl)<limit and len(r[-1-e][0])==1:
        cl.extend([r[-1-e][0][0]]*r[-1-e][1]); e+=1
    m=len(cl)
    if m<minlen: return
    cells=bytes(cl)     # nearest first
    res=CCACHE.get(cells,0)
    if res==0:
        a=np.frombuffer(cells,dtype=np.uint8); best=None
        for P in range(PMIN, min(maxp, m//minrep)+1):
            eq=(a[:-P]==a[P:]).astype(np.int8)
            # longest run of ones
            d=np.diff(np.concatenate(([0],eq,[0])))
            st=np.flatnonzero(d==1); en=np.flatnonzero(d==-1)
            if len(st)==0: continue
            k=np.argmax(en-st); L=int(en[k]-st[k])+P
            n=L//P
            if n>=minrep and (best is None or n*P>best[1]*best[2]+P): best=(int(st[k]),P,n)
        res=best; CCACHE[cells]=res
    if not res: return
    o,P,n=res
    w=tuple(cells[o:o+P])
    above=cells[:o]; below=cells[o+n*P:]
    del r[len(r)-e:]
    for b in reversed(below): S.push(b)
    S.pushrun(w,n)
    for b in reversed(above): S.push(b)

def run(maxsteps, report=None, ce=300, init=None):
    L=Stack(); R=Stack(); st=0; t=0; macros=0; pos=0; npL=0; npR=0
    if init:
        L,st=init
    while t<maxsteps:
        if R.r and R.r[-1][1]>=2 and len(R.r[-1][0])>1:
            w,n=R.r[-1]; x=gcross(w,st,1)
            if x:
                R.r.pop(); L.pushrun(tuple(reversed(x[0])),n); t+=n*x[1]; macros+=1; pos+=n*len(w); continue
        if st==0:   # A
            if R.peek(2)==[1,0]:
                x=L.toprun('A')
                if x:
                    j,c=x; w,n=L.r.pop()
                    R.pop(); R.pop()
                    compress_any(R); R.pushrun(bk(j),c); R.push(0); R.push(1)
                    if HOOK: HOOK('A',j,c,t,L,R,st)
                    t+=c*(30*j+5); macros+=1; pos-=c*len(w)
                    if JUMP and j==0: t=JUMP(t,L,R,st)
                    continue
        elif st==2: # C
            if L.peek(1)==[1]:
                x=R.toprun('B')
                if x:
                    j,c=x; w,n=R.r.pop()
                    L.pop(); compress_any(L); L.pushrun(cblk(j),c); L.push(1)
                    if HOOK: HOOK('C',j,c,t,L,R,st)
                    t+=c*(6*j+7); macros+=1; pos+=c*len(w); continue
        r=R.pop(); tr=T[(st,r)]
        if tr is None: return ('HALT',t,L,R,st)
        wr,d,ns=tr
        if d==1:
            if not R.r and EDGE: EDGE(t,L,st)
            L.push(wr); npL+=1
            if npL>=ce: npL=0; compress_any(L)
        else:
            R.push(wr); npR+=1
            if npR>=ce: npR=0; compress_any(R)
            if L.r and L.r[-1][1]>=2 and len(L.r[-1][0])>1:
                w,n=L.r[-1]; x=gcross(w,ns,-1)
                if x:
                    L.r.pop(); R.pushrun(tuple(reversed(x[0])),n); t+=n*x[1]; macros+=1; pos-=n*len(w)
            R.push(L.pop())
        if d==-1:
            # we pushed written cell then moved left: head reads the cell popped from L
            pass
        st=ns; t+=1; pos+=d
        if report: report(t,L,R,st,pos)
    return ('MAX',t,L,R,st,macros)


def canon(S, minlen=60):
    """Compress every long raw stretch of S into runs (cached), and merge equal neighbouring runs."""
    r=S.r; out=[]; i=0; n=len(r)
    while i<n:
        w,c=r[i]
        if len(w)==1:
            j=i; cl=[]
            while j<n and len(r[j][0])==1:
                cl.extend([r[j][0][0]]*r[j][1]); j+=1
            if len(cl)>=minlen:
                # cells bottom..top in stack order; compress on reversed (nearest-first) bytes
                tmp=Stack(); tmp.r=[[ (b,),1] for b in cl]
                compress_any(tmp, minlen=minlen, limit=10**6)
                seg=tmp.r
            else:
                seg=r[i:j]
            for e in seg:
                if out and out[-1][0]==e[0]: out[-1][1]+=e[1]
                else: out.append([e[0],e[1]])
            i=j
        else:
            if out and out[-1][0]==w: out[-1][1]+=c
            else: out.append([w,c])
            i+=1
    S.r=out

class Jumper:
    """Cycle-level jump (observed induction, like rsim's trip jumps): at the same event, if the tape has the same words
    with counts changing by the same vector over two cycles and the step counts per cycle by a constant second
    difference, apply k more cycles at once, keeping every decreasing count at least MARGIN above zero."""
    MARGIN=4
    def __init__(s): s.H={}; s.jumps=0; s.cycles=0
    def __call__(s,t,L,R,st):
        canon(L); canon(R)
        sig=(st,tuple(w for w,n in L.r),tuple(w for w,n in R.r))
        cnt=[n for w,n in L.r]+[n for w,n in R.r]
        if len(s.H)>64: s.H.clear()
        h=s.H.setdefault(sig,[])
        h.append((cnt,t))
        if len(h)<4: return t
        del h[:-4]
        (c_,t_),(c0,t0),(c1,t1),(c2,t2)=h
        d=[b-a for a,b in zip(c1,c2)]
        if any(b-a!=dd for a,b,dd in zip(c0,c1,d)) or any(b-a!=dd for a,b,dd in zip(c_,c0,d)): return t
        dt1=t1-t0; dt2=t2-t1; dd=dt2-dt1
        if (t0-t_)!=dt1-dd: return t
        k=None
        for c,x in zip(c2,d):
            if x<0:
                kk=(c-s.MARGIN)//(-x)
                k=kk if k is None else min(k,kk)
        if k is None: k=10**6
        if k<2: return t
        i=0
        for e in L.r: e[1]+=k*d[i]; i+=1
        for e in R.r: e[1]+=k*d[i]; i+=1
        t+=k*dt2+dd*k*(k+1)//2
        s.jumps+=1; s.cycles+=k
        s.H.clear()
        return t
