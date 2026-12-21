"""Block accelerator for 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA using the proved crossA/crossC (lean/Levels.lean)."""
import sys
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

def run(maxsteps, report=None):
    L=Stack(); R=Stack(); st=0; t=0; macros=0; pos=0
    while t<maxsteps:
        if st==0:   # A
            if R.peek(2)==[1,0]:
                x=L.toprun('A')
                if x:
                    j,c=x; w,n=L.r.pop()
                    R.pop(); R.pop()
                    R.pushrun(bk(j),c); R.push(0); R.push(1)
                    t+=c*(30*j+5); macros+=1; pos-=c*len(w); continue
        elif st==2: # C
            if L.peek(1)==[1]:
                x=R.toprun('B')
                if x:
                    j,c=x; w,n=R.r.pop()
                    L.pop(); L.pushrun(cblk(j),c); L.push(1)
                    t+=c*(6*j+7); macros+=1; pos+=c*len(w); continue
        r=R.pop(); tr=T[(st,r)]
        if tr is None: return ('HALT',t,L,R,st)
        wr,d,ns=tr
        if d==1: L.push(wr)
        else: R.push(wr); R.push(L.pop()); 
        if d==-1:
            # we pushed written cell then moved left: head reads the cell popped from L
            pass
        st=ns; t+=1; pos+=d
        if report: report(t,L,R,st,pos)
    return ('MAX',t,L,R,st,macros)
