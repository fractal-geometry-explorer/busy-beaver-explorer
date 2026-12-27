from rounds import T
class Unknown(Exception): pass
def symcall(left, right, state, xstart, stop, maxsteps=3000):
    """known cells only; nested calls at cell xstart (entered in F with 01 on the left) jump to the return.
    Returns list of segments [(steps, (L,R,state) at end)] split at calls, final config."""
    tape={}
    for i,c in enumerate(left): tape[-1-i]=c
    for i,c in enumerate(right): tape[i]=c
    pos=0; s=state; n=0; segs=[]
    def cfg():
        lo=min(tape); hi=max(tape)
        return ([tape[i] for i in range(pos-1,lo-1,-1)], [tape[i] for i in range(pos,hi+1) if i<xstart] , s, pos)
    while True:
        if stop(s,pos,n,tape): segs.append((n,cfg())); return segs
        if pos==xstart:
            assert s=='F' and tape[pos-1]==1 and tape[pos-2]==0
            segs.append((n,cfg())); n=0
            tape[pos-1]=0; tape[pos-2]=0; pos-=3; s='A'; segs.append(('CALL',cfg())); continue
        if pos not in tape: raise Unknown('reads cell %d state %s step %d'%(pos,s,n))
        tr=T[(s,tape[pos])]
        if tr is None: raise Unknown('halt')
        tape[pos]=tr[0]; pos+=tr[1]; s=tr[2]; n+=1
        if n>maxsteps: raise Unknown('long')
