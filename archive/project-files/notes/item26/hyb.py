"""Cleanup values at every letter boundary of every phase, from the exact accelerated simulator (clock.Hybrid):
the crossings during cell-by-cell steps (the cleanup is never inside a batched tick)."""
import sys,re,collections
R='/home/user/busy-beaver-explorer/holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'
sys.path.insert(0,R); sys.path.insert(0,R+'/letters')
import clock
from parse import parse
M='1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE'
S='ABCDEF'
class H(clock.Hybrid):
    def __init__(s,*a):
        super().__init__(*a); s.bidx={}; s.pend={}; s.seq={}
    def grow(s):
        n=len(s.tp); super().grow()
        s.bidx={b+n:k for b,k in s.bidx.items()}
    def step(s):
        st0=s.st; p0=s.pos
        ok=super().step()
        if ok and s.bidx:
            if s.pos==p0+1 and s.pos in s.bidx: s.pend[s.bidx[s.pos]]=S[s.st]
            elif s.pos==p0-1 and p0 in s.bidx:
                k=s.bidx[p0]; c=s.pend.get(k,'?'); a=S[s.st]
                s.seq[k].append(c+a)
        return ok
def val(s):
    m=re.fullmatch(r'c?f(a*)',s)
    if m and len(m.group(1))>=2: return ('A',2*len(m.group(1))-2)
    m=re.fullmatch(r'c?((?:fag)*)(fa)?',s)
    if m and s: return ('v',2*(len(m.group(1))//3)+(0 if m.group(2) else -1))
    return ('?',s[:40])
code={'BC':'c','EF':'f','AF':'a','EC':'g'}
h=H(M); last=None; cur=None
lim=float(sys.argv[1])
for t,L,W in h.visits(lim):
    if t=='HALT': print('HALT'); break
    if last is not None and L==last+2: last=L; continue
    last=L
    if cur is not None:
        nk,Lw=cur; out=[]
        for k in range(nk+1):
            sq=''.join(code.get(p,'['+p+']') for p in h.seq[k] if p!='BE')
            out.append(val(sq))
        bad=[k for k,v in enumerate(out) if v[0]=='?']
        if len(sys.argv)>2 and clock.sci(t)==sys.argv[2]: print([h.seq[k][-12:] for k in range(3)])
        print(clock.sci(t), "letters",nk,'v0',out[0],'end',out[-1],'max v',max(v[1] for v in out if v[0]!='?') if len(bad)<len(out) else None,'unparsed',len(bad), flush=True)
    Ws=''.join(map(str,W)); Lw,rest=parse(Ws)
    w0=h.pos+L+2; b=w0; h.bidx={}; h.seq={}; h.pend={}
    for k,(j,x) in enumerate(Lw): h.bidx[b]=k; h.seq[k]=[]; b+=2*j+2
    h.bidx[b]=len(Lw); h.seq[len(Lw)]=[]
    cur=(len(Lw),Lw)
