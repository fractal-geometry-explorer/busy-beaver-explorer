import sys
from sim import *
li=int(sys.argv[1]); MAXT=int(sys.argv[2]); every=int(sys.argv[3]) if len(sys.argv)>3 else 0
tape,p,s,lo,hi=load(li); B0=p
t=0; ov=None; back=None; minp=p
while t<MAXT:
    c=tape.get(p,0); tr=T[(s,c)]
    if tr is None: print('HALT',t); break
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    np_=p+tr[1]; s=tr[2]; t+=1
    if ov is None and np_<lo: ov=t; print('overflow at',t)
    if ov is not None and back is None and np_>=B0-1:
        back=t; print('back near engine at',t-ov,'state',s,'pos',np_)
    p=np_
    if ov is not None and every and (t-ov)%every==0:
        print(t-ov, p, s, 'L', ltok(s_of(tape,B0-60,B0-2))[:20], '| E',s_of(tape,B0-1,B0+2),'| R',rtok(s_of(tape,B0+3,B0+200))[:60])
