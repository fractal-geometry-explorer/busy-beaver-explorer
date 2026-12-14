"""Single-call semantics for T45 (1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE), hub B1->C0 (gear screen):
a call enters word w in state B on w[0] with a 1 just left of it; a normal return is state C on the cell left of
that 1, which now holds 0.  Nested calls into the opaque rest X (entered in B with w[-1]==1) are replaced by
normal returns.  Returns (kind, w', subcalls, steps)."""
import sys
M='1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE'
def parse(m):
    T={}
    for i,s in enumerate(m.split('_')):
        for b in (0,1):
            t=s[3*b:3*b+3]
            T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
T=parse(M)
def call(w, maxsteps=10**6, sub=None):
    """sub(state, cells_left) -> handles entering X; default: only B with 1 on left = normal nested call."""
    tp=[1]+list(w)   # tp[0] is the '1' left of w
    n=len(w); pos=1; st=1; k=0; t=0
    while t<maxsteps:
        if pos==n+1:
            if st==1 and tp[n]==1:
                k+=1; tp[n]=0; pos=n-1; st=2; t+=1; continue
            return ('X', 'ABCDEF'[st], tp[1:], k, t)
        if pos==-1 or (pos==0 and False):
            pass
        if pos<0:
            return ('L', 'ABCDEF'[st], tp, k, t)
        r=T[(st,tp[pos])]
        if r is None: return ('HALT',None,tp,k,t)
        tp[pos]=r[0]; pos+=r[1]; st=r[2]; t+=1
        if pos==-1 and st==2 and tp[0]==0:
            return ('ok', None, tp[1:], k, t)
    return ('loop',None,tp,k,t)
if __name__=="__main__":
    for w in sys.argv[1:]:
        print(w, call([int(c) for c in w]))
