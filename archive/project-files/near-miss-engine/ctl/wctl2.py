"""Window CTL with inward DFAs (read from the blank end toward the head; state 0 = blank, d[0][0]=0).
Abstract config (s, Lw, Rw, lt, rt), Lw/Rw exact k cells nearest first, Rw[0] the head cell. lt/rt: DFA state after
reading the tail beyond the window from the blank end. Prepending x to a tail = d[q][x]; popping = all (x,p) with d[p][x]=q."""
import collections
from ctl import parse
DEAD=-1
class D:
    def __init__(s,d):  # d: list of [next0,next1], DEAD allowed
        s.d=d; s.pre=collections.defaultdict(list)
        for p,(a,b) in enumerate(d):
            if a!=DEAD: s.pre[a].append((0,p))
            if b!=DEAD: s.pre[b].append((1,p))
def run(m,AL,AR,k,q0=0,limit=4*10**6):
    T=parse(m); z=(0,)*k
    st=(q0,z,z,0,0); par={st:None}; todo=collections.deque([st])
    while todo:
        c=todo.popleft(); s,Lw,Rw,lt,rt=c
        x=Rw[0]; tr=T[(s,x)]
        if tr is None: return 'HALT',c,par
        w,dd,s2=tr; nxt=[]
        if dd=='R':
            lt2=AL.d[lt][Lw[-1]]
            if lt2==DEAD: return 'DEADL',c,par
            for (y,p) in AR.pre[rt]: nxt.append((s2,(w,)+Lw[:-1],Rw[1:]+(y,),lt2,p))
        else:
            rt2=AR.d[rt][Rw[-1]]
            if rt2==DEAD: return 'DEADR',c,par
            for (y,p) in AL.pre[lt]: nxt.append((s2,Lw[1:]+(y,),(Lw[0],w)+Rw[1:-1],p,rt2))
        if not nxt: return 'STUCK',c,par
        for n in nxt:
            if n not in par:
                par[n]=c; todo.append(n)
                if len(par)>limit: return 'LIMIT',None,par
    return 'CLOSED',len(par),par
def path(par,c):
    out=[]
    while c is not None: out.append(c); c=par[c]
    return out[::-1]
def show(c):
    s,Lw,Rw,lt,rt=c
    return '%s  {%s}%s|%s{%s}' % ('ABCDEF'[s], lt, ''.join(map(str,Lw[::-1])), ''.join(map(str,Rw)), rt)
