import sys
from sim import *
from parse import *
li=int(sys.argv[1]); tt=int(sys.argv[2]); a=int(sys.argv[3])
tape,p,s,lo,hi=load(li)
t=0; ov=None; mn=lo
while True:
    c=tape.get(p,0); tr=T[(s,c)]
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    p+=tr[1]; s=tr[2]; t+=1; mn=min(mn,p)
    if ov is None and p<lo: ov=t
    if ov is not None and t-ov>=tt and s=='C' and tape.get(p-1,0)==1 and s_of(tape,p,p+2) in ('010','110','000','100'): break
r,toks=lparse_tokens(tape,mn,p-2)
print('engine',p,'rem',r); print(' '.join(toks[:60]))
print('unparsed tail (right end = parse stop):', s_of(tape,max(mn,mn+r-40),mn+r-1))
