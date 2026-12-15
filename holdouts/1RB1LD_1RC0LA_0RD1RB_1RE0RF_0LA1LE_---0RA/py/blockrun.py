"""Exact block accelerator for 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA (14 December 2026).

usage: python3 holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/blockrun.py STEPS [--log FILE] [--check STEPS]

The tape is kept as two stacks of runs (word, count) left and right of the head. Three kinds of jump are used, all
exact (the step count included):
  * crossA / crossC of lean/Levels.lean (proved for every j and c): A going left over c blocks 1^(6j+1) 00 with
    `10` under the head, in c(30j+5) steps, and C going right over c units 110 (10)^(3j) with a 1 behind it, in
    c(6j+7) steps;
  * any other run of n >= 2 equal words, when one copy, entered at its near edge in state s, is left at its far edge
    in state s without the head stepping back out of it: then every copy does the same, so the whole run is crossed
    at once (the copy is simulated cell by cell, so this is a plain simulation argument, not an observation);
  * everything else is simulated step by step. Raw stretches are compressed into runs of their longest periodic part.
The words that need the second kind are the mid-turn pairs 1^(6j+3) 0 110 110 (10)^(3j+4) (two blocks of level j+1
caught by the turning head) and their rotations.
--log writes, at each phase change (the head reaching the right end of the tape), the tape left of the head as
tokens: Cj^n = n blocks 00 1^(6j+1), other cells as 0/1 strings.
"""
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
EDGE=None
HOOK=None   # called as HOOK(t, L, R) after every crossA over the reservoir (level 0)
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
                    t+=c*(30*j+5); macros+=1; pos-=c*len(w)
                    if HOOK and j==0: HOOK(t,L,R)
                    continue
        elif st==2: # C
            if L.peek(1)==[1]:
                x=R.toprun('B')
                if x:
                    j,c=x; w,n=R.r.pop()
                    L.pop(); compress_any(L); L.pushrun(cblk(j),c); L.push(1)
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
        st=ns; t+=1; pos+=d
        if report: report(t,L,R,st,pos)
    return ('MAX',t,L,R,st,macros)



def tokens(L):
    toks=[]; raw=''
    for w,n in L.r:
        k=WORDS.get(w) if len(w)>1 else None
        if k:
            if raw: toks.append(raw); raw=''
            toks.append(f"{k[0]}{k[1]}^{n}")
        else:
            raw+=''.join(map(str,reversed(w)))*n
    if raw: toks.append(raw)
    return toks


def direct(t):
    tape={}; p=0; s=0
    for _ in range(t):
        w,d,ns=T[(s,tape.get(p,0))]; tape[p]=w; p+=d; s=ns
    return tape,p,s


def cells(S):
    out=[]
    for w,n in reversed(S.r): out.extend(list(w)*n)
    return out


def main(argv):
    global EDGE
    import json, time
    steps=int(float(argv[0])) if argv and not argv[0].startswith('--') else 10**9
    if '--check' in argv:
        n=int(float(argv[argv.index('--check')+1]))
        res=run(n); t=res[1]; tape,p,s=direct(t)
        l=cells(res[2]); r=cells(res[3])
        ok=s==res[4] and all(tape.get(p-1-i,0)==b for i,b in enumerate(l)) and all(tape.get(p+i,0)==b for i,b in enumerate(r))
        ok=ok and not [k for k,v in tape.items() if v and not (p-len(l)<=k<p+len(r))]
        print(f"check at step {t}: {'equal to the direct run' if ok else 'DIFFERENT'}")
        return 0 if ok else 1
    log=open(argv[argv.index('--log')+1],'a') if '--log' in argv else None
    last=[-10**18]
    def edge(t,L,st):
        if t-last[0] > max(10**6, t//50):
            if log: log.write(json.dumps({'t':t,'st':st,'tape':tokens(L)})+'\n'); log.flush()
            print(f"phase change at step {t:,}", flush=True)
        last[0]=t
    EDGE=edge
    t0=time.time(); res=run(steps)
    print(('HALT at step ' if res[0]=='HALT' else 'no halt by step ')+f"{res[1]:,}", f"({res[5] if len(res)>5 else 0} jumps, {time.time()-t0:.0f} s)")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
