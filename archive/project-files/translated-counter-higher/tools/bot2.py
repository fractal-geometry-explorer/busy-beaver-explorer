import io,contextlib,sys
with contextlib.redirect_stdout(io.StringIO()):
    from dsim import dleft,T
def step_out(t,W,R,steps=4000):
    """run from decstack W (TB t) {{C}}> R until head (state A) leaves the last dec digit to the left,
       or a RecT-like moment; return right side from the first cell of the last digit."""
    left,marks=dleft(t,W)
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(R): tape[i]=c
    lastd=marks[-1]-len(left)
    h=0;q=2
    for st in range(steps):
        if h<lastd:
            return st,'ABCDEF'[q],h-lastd,''.join(str(tape.get(i,0)) for i in range(lastd,lastd+30))
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
    return None
if __name__=='__main__':
    R=eval(sys.argv[1])+[0]*40
    for W in sys.argv[2:]: print(W,step_out('2',W,R))
