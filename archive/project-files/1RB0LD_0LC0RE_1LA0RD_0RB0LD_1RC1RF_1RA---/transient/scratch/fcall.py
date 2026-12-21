import sys
from sim import *
from parse import *
li=int(sys.argv[1]); B=int(sys.argv[2]); X=int(sys.argv[3]); MAXT=int(sys.argv[4]); W=int(sys.argv[5]) if len(sys.argv)>5 else 40
tape,p,s,lo,hi=load(li)
t=0; ov=None; X+=B
while t<MAXT:
    c=tape.get(p,0); tr=T[(s,c)]
    if tr is None: print('HALT'); break
    lp = s=='C' and c==0 and tape.get(p+1,0) and tape.get(p+2,0) and tape.get(p-1,0) and not tape.get(p-2,0) and tape.get(p-3,0)
    if ov is not None and lp: print(f'{t-ov:7d} LONG P2 at {p-B:+d}')
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    np_=p+tr[1]; ns=tr[2]; t+=1
    if ov is None and np_<lo: ov=t
    if ov is not None and p==X-1 and np_==X: print(f'{t-ov:7d} call {ns} | {s_of(tape,X,X+W)}')
    if ov is not None and p==X and np_==X-1: print(f'{t-ov:7d}  ret {ns} | {s_of(tape,X,X+W)}')
    p=np_; s=ns
