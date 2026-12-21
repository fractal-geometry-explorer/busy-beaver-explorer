# local-rule finder for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA
# config: Lw (nearest-first list), state q in 'ABCDEF', 'R' = head reads Rw[0] ({{q}}>), Rw list.
import random
TM='1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA'
T={}
for qi,row in enumerate(TM.split('_')):
    for b in range(2):
        x=row[3*b:3*b+3]
        T[('ABCDEF'[qi],b)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,x[2])
def run_window(Lw,q,Rw,maxsteps=200000,stop=None):
    """simulate with unknown outside; return exit description. Lw nearest-first. head reads Rw[0].
    Exit when head would read a cell outside the window."""
    L=list(Lw); R=list(Rw)   # L nearest-first, R: R[0] under head
    steps=0
    while steps<maxsteps:
        if stop and stop(L,q,R,steps): return ('stop',tuple(L),q,tuple(R),steps)
        if not R: return ('exitR',tuple(L),q,steps)       # head would read beyond: config L {{q}}> r
        t=T[(q,R[0])]
        if t is None: return ('HALT',steps)
        w,d,nq=t; steps+=1
        if d==1:
            L.insert(0,w); R.pop(0)
        else:
            R[0]=w
            if not L: return ('exitL',q,tuple(R),steps)   # config l <{{q}} R
            R.insert(0,L.pop(0))
        q=nq
    return ('timeout',)
def fmt(xs): return '['+';'.join(map(str,xs))+']'
