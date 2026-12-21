import io,contextlib,sys
with contextlib.redirect_stdout(io.StringIO()):
    from half2 import T,Rl,sp
# left: wall + TDig base + digits, then C at h=0 reading right list
def run(left,right,steps,lo=-60,hi=40,every=False):
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    h=0;q=2;prevd=None
    for st in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)]
        if d!=prevd:
            print(st,''.join(('['+'ABCDEF'[q]+']' if i==h else '')+str(tape.get(i,0)) for i in range(lo,hi)))
        prevd=d;tape[h]=w;h+=d;q=nq
