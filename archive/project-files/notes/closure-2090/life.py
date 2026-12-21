import sys, pickle; sys.path.insert(0,'.'); sys.path.insert(0,'/home/user/work/fs')
import msim
from msim import *
from glue import ischeck_sym
from fgram import stack, enc
def cells(x): return len(x) if isinstance(x,str) else len(x[0])*x[1]
def frames_with_pos(c):
    L,R=norm(c)
    # positions: cumulative cells from left end
    tot=sum(cells(x) for x in L)
    K=min(len(L),300); head=L[:-K]; tail=L[-K:]
    base=sum(cells(x) for x in head)
    s,vals=enc(tail)
    # map string index -> cell offset
    st,_=stack(tail)
    # recompute offsets by walking: build cell offset per char of s
    off=[];o=0
    for x in tail:
        if isinstance(x,str):
            for ch in x: off.append(o); o+=1
        else:
            w,n=x
            if n>=4 and w in ('11','10','00','01'): off.append(o); o+=2*n
            else:
                for ch in w*n: off.append(o); o+=1
    import fgram
    out=[]
    for m in fgram.FR.finditer(s):
        j=fgram.cnt(s,m.start(1),m.end(1),vals,'11'); a=fgram.cnt(s,m.start(2),m.end(2),vals,'10')
        b=fgram.cnt(s,m.start(3),m.end(3),vals,'10') if m.group(3) is not None else None
        out.append((base+off[m.start(1)], j, a, b))
    return out, tot
s=Sim(); N=float(sys.argv[2]); a0=float(sys.argv[1])
log=[]
while s.steps<N:
    c=s.c
    if ischeck_sym(c):
        st0=s.steps; kind='ABCDEF'[c.state]
        if jump(s):
            if st0>=a0:
                fr,tot=frames_with_pos(s.c)
                log.append((st0,kind,[f for f in fr if f[1]>=3 or f[2]>=3],tot))
            continue
    s.move()
pickle.dump(log,open('/tmp/life.pkl','wb'))
print(len(log))
