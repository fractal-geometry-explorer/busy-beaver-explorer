"""Table T45 (three holdouts) phase by phase, and the far end of its word forecast on its own.  See README.md,
section "The word is the count, written in blocks".

The word right of the clock is a row of blocks D_j^x = 1 x 1^(2j-1) 0 and an end.  `caps` gives the number of trips
(B-calls) every suffix can still answer; `run` gives the word after that many trips and any further calls without
doing the trips one by one: a block only passes calls on, and a suffix is looked at only when a call reaches it that is
not a plain trip.  Every answer is computed, none is assumed.

usage (START = 1RB0RA_..., 1RB0RE_... or 1RB1RF_...; the engine works in the lettering of the first machine):
  python3 farend.py orbit START SECONDS OUT     the run, one line per phase; the word at each phase start goes to OUT
  python3 farend.py check START SECONDS         the same against cwmodel.py (K, R and the word at every failed tick)
  python3 farend.py digits OUT                  K = sum of (2 - j), the digit law, and the smallest count, at every phase
  python3 farend.py forecast OUT                the first cells of each phase from the last cells of the one before
"""
import os
import re
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cwmodel  # noqa: E402

MAIN = '1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE'
sys.setrecursionlimit(10 ** 6)
M = cwmodel.Model(MAIN)
T = {}
for _i, _r in enumerate(MAIN.split('_')):
    for _b in (0, 1):
        _x = _r[3 * _b:3 * _b + 3]
        T['ABCDEF'[_i], _b] = None if _x == '---' else (int(_x[0]), 1 if _x[1] == 'R' else -1, _x[2])


class Bad(Exception):
    pass


def call(st, w):
    """Enter w on its first cell in state st, coming from the left; (state on leaving to the left, word)."""
    w = bytearray(w) + bytearray(4)
    p = n = 0
    while p >= 0:
        if p >= len(w):
            w += bytearray(len(w))
        t = T[st, w[p]]
        if t is None:
            return 'HALT', bytes(w).rstrip(b'\0')
        w[p] = t[0]
        p += t[1]
        st = t[2]
        n += 1
        if n > 10 ** 8:
            raise Bad('a call longer than 10^8 steps')
    return st, bytes(w).rstrip(b'\0')

def fill(E):
    "B-calls until one is not answered E: (N, word before)"
    N=0;k=0;w=E
    while True:
        r=M.Pk(k,w)
        if r is None: break
        w=r[0]; N+=2<<k; k+=1
    while k>=0:
        r=M.Pk(k,w)
        if r is not None: w=r[0]; N+=2<<k
        k-=1
    while True:
        a,x=call('B',w)
        if a!='E': return N,w,a,x
        w=x;N+=1

def parse(w):
    "letters (j,x) with their positions, then the start of the end region"
    i=0; out=[]; n=len(w)
    while i+3<n and w[i]==1:
        e=w.find(b'\0',i+2)
        if e<0: break
        r=e-i-2
        if r%2==0: break
        out.append(((r+1)//2,w[i+1])); i=e+1
    return out,i

endN = {}

def Nend(E):
    if E not in endN: endN[E]=fill(E)[0]
    return endN[E]

def caps(w):
    L,i=parse(w); E=w[i:]; N=[0]*(len(L)+1); N[-1]=Nend(E)
    for k in range(len(L)-1,-1,-1):
        j,x=L[k]; m=1<<(j-1); v=N[k+1]
        N[k]=x+2*(v>>(j-1))+(2 if (v&(m-1))==m-1 else 0)
    return L,i,N

em = {}

def endapply(E,n,tail):
    key=(E,n,tail)
    if key in em: return em[key]
    w=E;p=n>>1;k=0
    while p:
        if p&1:
            r=M.Pk(k,w)
            if r is None: raise Bad('end')
            w=r[0]
        p>>=1;k+=1
    if n&1:
        a,w=call('B',w)
        if a!='E': raise Bad('endB')
    ans=[]
    for c in tail:
        a,w=call(c,w); ans.append(a)
    em[key]=(''.join(ans),w); return em[key]

class Node:
    "the word from letter k on: plain B-calls are only counted until some other call (or the overflow) comes"
    __slots__=('k','cells','pend','cap','child','live','W','j')
    def __init__(s,k,W): s.k=k; s.W=W; s.pend=0; s.cap=W.N[k]; s.live=False; s.child=None; s.cells=None
    def wake(s):
        s.live=True; W=s.W; k=s.k; n=s.pend
        if k==W.nL:
            _,s.cells=endapply(W.E,n,''); return
        j,x=W.L[k]; s.j=j; s.cells=bytearray(W.w[W.pos[k]:W.pos[k+1]]); s.child=Node(k+1,W)
        sk=n-4-(n&1) if n>6 else 0
        s.child.pend=(1<<(j-1))*(sk>>1)
        assert s.child.pend<=s.child.cap
        for _ in range(n-sk):
            a=s.sim('B')
            if a!='E': raise Bad(('plain',a,k,W.nL))
    def call(s,c):
        if not s.live:
            if c=='B' and s.pend<s.cap: s.pend+=1; return 'E'
            s.wake()
        return s.sim(c)
    def sim(s,c):
        if s.k==s.W.nL:
            a,s.cells=call(c,s.cells)
            if a in('HALT','LONG'): raise Bad(a+' in the end')
            return a
        w=s.cells; n=len(w); p=0; st=c; ch=s.child
        while p>=0:
            if p==n:
                st=ch.call(st); p-=1; continue
            t=T[st,w[p]]
            if t is None: raise Bad('HALT in letter %d of %d'%(s.k,s.W.nL))
            w[p]=t[0]; p+=t[1]; st=t[2]
        return st
class Word: pass
def run(w,n,tail,C=None):
    """n plain B-calls (all answered E) and then the explicit calls tail; (answers to tail, word)"""
    W=Word(); W.w=w; W.L,i,W.N=C or caps(w); W.E=w[i:]; W.nL=len(W.L); W.pos=[0]
    for a,_ in W.L: W.pos.append(W.pos[-1]+2*a+2)
    r=Node(0,W); r.pend=n
    ans=''.join(r.call(c) for c in tail); out=[]; nd=r
    while nd is not None:
        if not nd.live:
            if nd.pend==0: out.append(w[W.pos[nd.k]:]); break
            nd.wake()
        out.append(bytes(nd.cells)); nd=nd.child
    return ans,b''.join(out).rstrip(b'\0')

def lcs(x,y):
    n=min(len(x),len(y))
    if x[len(x)-n:]==y[len(y)-n:]: return n
    lo,hi=0,n
    while hi-lo>1:
        m=(lo+hi)//2
        if x[len(x)-m:]==y[len(y)-m:]: lo=m
        else: hi=m
    return lo

def bounds(w):
    L,i=parse(w); p=0; B=[0]
    for a,_ in L: p+=2*a+2; B.append(p)
    return B

def cut(x,p):
    "first position >= p that is a letter boundary for every alignment that parses far"
    p=max(p,0); best=[]
    for s in range(p,min(p+12,len(x))):
        if s and x[s-1]!=0: continue
        i=s; st=[s]; n=len(x)
        while i+3<n and x[i]==1 and len(st)<60:
            e=x.find(b'\0',i+2)
            if e<0 or (e-i-2)%2==0: break
            i=e+1; st.append(i)
        best.append(st)
    if not best: return len(x)
    m=max(len(b) for b in best); best=[set(b) for b in best if len(b)>=m-3 or len(b)>=50]
    c=set.intersection(*best)
    return min(c) if c else len(x)

def adv(E,tails=('BEAA','BEAAA')):
    C=caps(E); xs=[]
    for t in tails:
        a,x=run(E,C[2][0],t,C); xs.append(x)
    m=min(lcs(xs[0],x) for x in xs[1:]); x=xs[0]; p=len(x)-min(m,len(x))
    q=cut(x,p)
    return x[q:],a

def lcp(x,y):
    m=0
    while m<len(x) and m<len(y) and x[m]==y[m]: m+=1
    return m

def nxt(w):
    "full map from blank-left start with word w to the next blank-left failed tick: (word at its start) or halt"
    o=('ts',[],0,w,0); first=True; mx=0
    while o[0]=='ts':
        if not first and not any(o[1]): 
            # is the next step a stack step?
            pass
        k,i,o2=M.next(o[1],o[2],o[3])
        if k=='stack' and not first: return o[3],i
        if not first: mx=max(mx,o[-1])
        first=False; o=o2
    return o

def trunc(w,L):
    B=bounds(w); c=[b for b in B if len(w)-b>=L]
    return w[c[-1]:] if c else w

def stackstep(j, w):
    """The clock from block j on blank tape: K and R of the failed tick, the word there, and what the plain run gives."""
    C = caps(w)
    P = C[2][0] // 2 + (1 << j) - 1
    K = (P + 1).bit_length() - 1
    R = P + 1 - (1 << K)
    cur = run(w, 2 * (C[2][0] // 2), '', C)[1]
    return K, R, cur, M.xrun(M.PL + M.stk(K, R), M.PR + list(cur), M.Z)


def warm(m, k0=20):
    """The run of m by cwmodel.py up to the first clock on blank tape with a failed tick K >= k0: (block, word)."""
    mm = cwmodel.Model(m)
    o = mm.start()
    while o[0] == 'ts':
        s = o
        kind, info, o = mm.next(s[1], s[2], s[3])
        if kind == 'stack' and info['K'] >= k0 and not any(s[1]):
            return s[2], bytes(s[3])
    raise Bad('halt')


def orbit(m, secs, out=None, check=False):
    j, w = warm(m)
    t0 = time.time()
    f = open(out, 'w') if out else None
    while time.time() - t0 < secs:
        K, R, cur, o = stackstep(j, w)
        note = ''
        if check:
            kind, info, o2 = M.next([], j, w)
            note = 'same as cwmodel' if (kind, info['K'], info['R'], o2) == ('stack', K, R, o) else 'DIFFERENT'
        print('K', K, 'word', len(w), 'blocks', len(parse(w)[0]), 'plain run', o[-1] if o[0] == 'ts' else o[:2], note,
              flush=True)
        if f:
            print(K, ''.join(map(str, w)), file=f, flush=True)
        while o[0] == 'ts' and any(o[1]):
            _, _, o = M.next(o[1], o[2], o[3])
        if o[0] != 'ts':
            print('END', o[:2])
            return
        j, w = o[2], bytes(o[3])


def digits(L):
    """Number of blocks before the digit part: the longest end of the row made of D_1^1 (digit 1) and D_2^0 D_1^0 (0)."""
    k = len(L)
    d = ''
    while k > 0:
        if L[k - 1] == (1, 1):
            d += '1'
            k -= 1
        elif k > 1 and L[k - 2:k] == [(2, 0), (1, 0)]:
            d += '0'
            k -= 2
        else:
            break
    return k, d


def load(fn):
    return [(int(a), bytes(map(int, b))) for a, b in (x.split() for x in open(fn))]


def main():
    cmd = sys.argv[1]
    if cmd in ('orbit', 'check'):
        orbit(sys.argv[2], float(sys.argv[3]), sys.argv[4] if cmd == 'orbit' else None, cmd == 'check')
    elif cmd == 'digits':
        for K, w in load(sys.argv[2]):
            L, i, N = caps(w)
            k, d = digits(L)
            low = min(n.bit_length() for n in N[:k + 1])
            print('K', K, 'sum(2-j)', sum(2 - a for a, _ in L), 'digits', len(d), 'are the last binary digits of count+2:',
                  bin(N[k] + 2)[2:].endswith(d), 'fewest bits left of them', low)
    elif cmd == 'forecast':
        W = load(sys.argv[2])
        for (K, w), (K2, w2) in zip(W, W[1:]):
            if len(w) < 300:
                continue
            a, b = nxt(trunc(w, 230)), nxt(trunc(w, 185))
            n = lcp(a[0], b[0])
            print('K', K2, 'cells forecast', n, 'right', lcp(a[0], w2) >= n)


if __name__ == '__main__':
    main()
