import sys
from engine import Engine
M=sys.argv[1]; N=float(sys.argv[2]); RS=sys.argv[3] if len(sys.argv)>3 else 'D'
e=Engine(M); e.run(N)
t=e.tape
def top():
    return e.st==RS and e.p>=e.hi-1 and t[e.p]==0 and t[e.p+1]==0 and t[e.p+2]==0
# advance to a top-level failing jump
while True:
    while not top(): e.run(e.steps+1)
    s0=e.steps
    if e.try_jump(): continue
    break
print('failed top at',e.steps)
def view(width=130):
    q=e.lo
    while t[q]==0: q+=1
    out=[]; x=q; end=min(e.hi, q+width)
    while x<=end:
        if x==e.p: out.append(f'{e.st}>{t[x]}'); x+=1; continue
        y=t[x]; z=x
        while z<=end and z!=e.p and t[z]==y: z+=1
        out.append(('1' if y else '0')+(f'^{z-x}' if z-x>1 else '')); x=z
    return ' '.join(out), e.p-q
T=e.T; n=0; start=e.p
while True:
    if e.st==RS and t[e.p]==0 and t[e.p-1]==1:
        if top() and e.p>start: break
        v,off=view()
        if off<140: print(e.steps, off, v)
        # try jump in bulk if possible
        if e.try_jump(): continue
    r=t[e.p]; w,d,ns=T[(e.st,r)]; t[e.p]=w; e.p+=d; e.st=ns; e.steps+=1
    if e.p<e.lo: e.lo=e.p
print('end',e.steps)
