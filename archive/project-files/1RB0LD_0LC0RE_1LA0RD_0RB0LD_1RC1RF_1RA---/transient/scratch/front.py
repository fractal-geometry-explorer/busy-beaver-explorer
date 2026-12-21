import sys
from sim import *
from parse import *
li=int(sys.argv[1]); B=int(sys.argv[2]); every=int(sys.argv[3]); MAXT=int(sys.argv[4])
tape,p,s,lo,hi=load(li); mx=hi
t=0; ov=None; nxt=0; lp=[]
while t<MAXT:
    c=tape.get(p,0); tr=T[(s,c)]
    if tr is None: print('HALT'); break
    if ov is not None and s=='C' and c==0 and tape.get(p+1,0) and tape.get(p+2,0) and tape.get(p-1,0) and not tape.get(p-2,0) and tape.get(p-3,0): lp.append((t-ov,p-B))
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    p+=tr[1]; s=tr[2]; t+=1; mx=max(mx,p)
    if ov is None and p<lo: ov=t
    if ov is not None and t-ov>=nxt and s=='C' and p==B:
        rr,ri=rparse(tape,B+3,mx)
        print(f'{t-ov:7d} eng {s_of(tape,B-1,B+2)} rstop {ri-B:+5d} R {rtok(s_of(tape,B+3,B+150))[:70]}')
        nxt=t-ov+every
print('long P2 (t,pos-B):',lp)
