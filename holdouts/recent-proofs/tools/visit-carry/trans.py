"""Overflow-to-overflow transitions as (shape, counts) -> (shape, counts), to fit count rewrites."""
import sys, re, json, time, math
from lazy6 import Batched6
from canon import canon, cellsof
sp=lambda x: None if x=='-' else (x.split(',')[0],x.split(',')[1],int(x.split(',')[2]))
tm,a,b,secs,nl=sys.argv[1],sp(sys.argv[2]),sp(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5])
out=open(sys.argv[6],'w')
z=Batched6(tm,a,b); last=(0,0); t0=time.time(); prev=None
def runs(s):
    r=[]
    for w in s.split():
        m=re.match(r'(.*?)(?:\*(\d+))?$',w); r.append((m.group(1),int(m.group(2) or 1)))
    return r
while time.time()-t0<secs:
    if z.run_batched(50): print('HALT'); break
    o=(z.Ls.overflows,z.Rs.overflows)
    if o==last: continue
    trig='L' if o[0]!=last[0] else 'R'; last=o
    cl=cellsof(z.Ls); cr=cellsof(z.Rs)
    L=runs(canon(z.Ls,cl[:120]))[:nl]; R=runs(canon(z.Rs,cr[:400]))
    st=dict(o=o,trig=trig,q='ABCDEF'[z.q],h=z.h,L=L,R=R,lg=round(math.log10(z.rawsteps()),2))
    out.write(json.dumps(st)+'\n')
