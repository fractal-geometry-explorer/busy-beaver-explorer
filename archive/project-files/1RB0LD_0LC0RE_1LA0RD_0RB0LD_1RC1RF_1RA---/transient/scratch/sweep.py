import sys
from sim import *
from parse import *
from lrle import rle
li=int(sys.argv[1]); W=int(sys.argv[2])
tape,p,s,lo,hi=load(li); B0=p
r,toks=lparse_tokens(tape,lo,p-2,0)
before=s_of(tape,lo-4,lo+W)
t=0; ov=None; first={}; maxr=None
log=[]
while t<400000:
    c=tape.get(p,0); tr=T[(s,c)]
    if tr is None: print('HALT'); break
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    np_=p+tr[1]; ns=tr[2]; t+=1
    if ov is None and np_<lo: ov=t
    if ov is not None:
        if tr[1]==1 and np_ not in first: first[np_]=(t-ov,ns)
        if np_>=B0+30: break
    p=np_; s=ns
print('ov',ov,'reach B0+30 at',t-ov)
after=s_of(tape,lo-4,lo+W)
print('before',before); print('after ',after)
print('states at first right-crossing:',''.join(first.get(x,(0,'.'))[1] for x in range(lo-4,lo+W+1)))
