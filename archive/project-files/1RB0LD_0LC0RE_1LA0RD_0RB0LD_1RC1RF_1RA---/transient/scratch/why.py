import sys
from sim import *
from parse import *
li=int(sys.argv[1]); times=[int(x) for x in sys.argv[2].split(',')]
tape,p,s,lo,hi=load(li)
t=0; ov=None; ti=0; mn=lo; mx=hi; want=False
while ti<len(times):
    c=tape.get(p,0); tr=T[(s,c)]
    if tr is None: print('HALT',t); break
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    p+=tr[1]; s=tr[2]; t+=1; mn=min(mn,p); mx=max(mx,p)
    if ov is None and p<lo: ov=t
    if ov is not None and t-ov>=times[ti]: want=True
    if want and s=='C' and tape.get(p-1,0)==1 and s_of(tape,p,p+2) in ('010','110','000','100'):
        lr=lparse(tape,mn,p-2); rr,ri=rparse(tape,p+3,mx)
        print(t-ov,'engine',p,s_of(tape,p,p+2),'lrem',lr,'(left parse stops at cell',mn+lr-1,')','rrem',rr,'rstop',ri,s_of(tape,ri,ri+12))
        want=False; ti+=1
