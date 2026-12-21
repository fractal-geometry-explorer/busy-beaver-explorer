import sys,collections
from sim import *
from parse import *
res=collections.Counter(); ex={}
for li in range(int(sys.argv[1]),int(sys.argv[2])):
    tape,p,s,lo,hi=load(li); B0=p
    pre=s_of(tape,B0-1,B0+2)+s
    t=0; ov=None; out=None; endinfo=None; endent=None
    while t<200000:
        c=tape.get(p,0); tr=T[(s,c)]
        if tr is None: out='HALT'; break
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        np_=p+tr[1]; ns=tr[2]; t+=1
        if ov is None and np_<lo: ov=t; endent=(s, s_of(tape,lo-2,lo+5))
        if ov is not None and endinfo is None and np_>=lo+6: endinfo=ns
        if ov is not None and p==B0-1 and np_==B0: out=ns; break
        p=np_; s=ns
    key=(pre,endent,endinfo,out); res[key]+=1; ex.setdefault(key,li)
for k,v in sorted(res.items(),key=lambda x:-x[1]): print(v,ex[k],k)
