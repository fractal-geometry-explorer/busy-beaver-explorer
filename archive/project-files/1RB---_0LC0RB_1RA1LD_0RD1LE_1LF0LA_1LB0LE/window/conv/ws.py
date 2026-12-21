# Token-level epoch simulator mirroring lean/Walk.lean (vis / wstep / uvis) exactly.
import sys
sys.setrecursionlimit(100000)
Pre = list("oDDoDDDDDoDDooDDoDooDoDoDDDoDDoDoooDDDDo")
I1 = list("iooiiiiiiiiiioiii"); I0 = list("oooiiiiiiiiiioiii")
class NoFlush(Exception): pass

def incNil(n):
    out=[]
    while n>0:
        n-=1
        out.append('i' if n%2==1 else 'o'); n//=2
    return out

def pure_carry(L, j, m):
    """m visits at L[j] of a pure word L (modified in place); returns carries passed past the end."""
    while m>0 and j<len(L):
        t=L[j]
        if t=='D': m*=2
        elif t=='o':
            if m%2: L[j]='i'
            m//=2
        else:
            if m%2: L[j]='o'
            m=(m+1)//2
        j+=1
    return m

class Tape:
    def __init__(s, N, g, R):
        s.N=N; s.g=g; s.R=R   # g None => pure (R ignored)
        s.wsteps=0
    def pure(s):
        if s.g is None: return True
        if s.R: return False
        if s.g=='011': s.N.append('o')
        elif s.g=='001': s.N.append('i')
        elif s.g=='110': s.N.append('D')
        elif s.g=='000': pass
        else: return False
        s.g=None; return True
    def carry(s, j, m):
        """m visits at new-grid index j."""
        while m>0:
            m=pure_carry(s.N, j, m)
            if m==0: return
            j=len(s.N)
            if s.g is None:
                s.N.extend(incNil(m)); return
            s.wstep(); s.wsteps+=1; m-=1
    def wstep(s):
        g=s.g; R=s.R
        if g=='010': s.g='000'
        elif g=='000': s.g='011'
        elif g=='011': s.g='001'
        elif g=='110': s.uvis()
        elif g=='001':
            if not R: s.N+=['o','o']; s.g=None
            elif R[0]=='D':
                del R[0]; c=pure_carry(R,0,1)
                if c: R.extend(incNil(c))
                s.N.append('o'); s.g='110'
            elif R[0]=='o':
                del R[0]; s.N.append('o'); s.uvis()
            else:
                del R[0]; s.N.append('o'); s.g='000'
    def uvis(s):
        R=s.R; post=[]
        while True:
            if not R:
                s.N+=['D','i']; s.g=None; break
            t=R.pop(0)
            if t=='D':
                c=pure_carry(R,0,1)
                if c: R.extend(incNil(c))
                s.N.append('D')
            elif t=='o':
                s.N.append('D'); post.append(len(s.N))
            else:
                s.N.append('D'); s.g='011'; break
        for k in reversed(post):
            s.carry(k,1)

def epoch(w, nvis=253952, need_flush=True):
    """w: token list. returns new token list (pure) or raises NoFlush. Also returns flush visit."""
    X=list(w); c=pure_carry(X,0,2047)
    if c: X.extend(incNil(c))
    assert X[0]=='i', X[:3]
    T=Tape([],'011',X[1:])
    # deliver visits one at a time until flushed, then the rest in bulk
    k=0
    while not T.pure() and k<nvis:
        T.carry(0,1); k+=1
    flush=k if T.pure() else None
    if not T.pure():
        if need_flush: raise NoFlush((k,T.N,T.g,T.R))
        return None, None
    T.carry(0,nvis-k)
    return T.N, flush

def exc(w): return sum(-1 if t=='D' else 1 for t in w)
def S(w):
    from fractions import Fraction as F
    e=0; s=F(0)
    for t in w:
        s+=F(2)**e; e+= -1 if t=='D' else 1
    return s
if __name__=='__main__':
    f12="DoDDoDoDDDDDoDDoDoiiDoioiiiDDoiiiiiiii"
    w=Pre+list(f12)+I0
    w13="oDDoDDDDDoDDooDDoDooDoDoDDDoDDoDoooDDDDoDoDDoDoDDDDDoDDoDoDoDoiDoiiDDoDDDDDDDDoDDoiiiiiiiDDoiioooo ioooooooiooiiiiiiiiiioiii".replace(' ','')
    out,fl=epoch(w)
    print(''.join(out)==w13, fl, len(out))
