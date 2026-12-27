import sys
from rounds import T
def symrun(left, right, state, stop, maxsteps=500):
    """left: list nearest-first (known cells), right: list from head. Unknown beyond -> error if read.
    stop(state, pos, steps) -> True to stop (pos relative to original head, 0=head)."""
    tape={}
    for i,c in enumerate(left): tape[-1-i]=c
    for i,c in enumerate(right): tape[i]=c
    pos=0; s=state; n=0
    while True:
        if stop(s,pos,n): break
        if pos not in tape: raise Exception('reads unknown cell %d at step %d state %s'%(pos,n,s))
        tr=T[(s,tape[pos])]
        if tr is None: raise Exception('halt')
        tape[pos]=tr[0]; pos+=tr[1]; s=tr[2]; n+=1
        if n>maxsteps: raise Exception('too long')
    lo=min(tape); hi=max(tape)
    L=[tape[i] for i in range(pos-1,lo-1,-1)]; R=[tape[i] for i in range(pos,hi+1)]
    return n,s,pos,L,R
if __name__=='__main__':
    pass
