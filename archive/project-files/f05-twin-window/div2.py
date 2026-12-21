import sys,random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py'); sys.path.insert(0,'/tmp/tw')
import rle, frames, gen_twins as g
from tree import table
from ctx import classify, K
def bad_first(M,tx,ty,L,budget):
    s=rle.from_list(M,L)
    try:
        while s.steps<budget:
            if not s.try_cross():
                q0=s.q; s.step()
                if s.q==5 and q0!=5:
                    l,r=rle.near(s,40); l=l.rjust(40,'0'); r=r.ljust(40,'0')
                    ctx={-2-i:int(c) for i,c in enumerate(reversed(l))}; ctx[-1]=int(r[0]); ctx[0]=1
                    for i,c in enumerate(r[2:]): ctx[1+i]=int(c)
                    if classify(tx,ty,ctx,3000).startswith('open'): return s.steps
    except rle.Halt: return None
    return None
def run(M,L,budget):
    s=rle.from_list(M,L)
    try:
        while s.steps<budget:
            if not s.try_cross(): s.step()
    except rle.Halt: return s.steps
    return None
random.seed(7)
pi=int(sys.argv[1]); x,y=g.PAIRS[pi]
fx,fy=frames.info(x)[1],frames.info(y)[1]; tx,ty=table(fx),table(fy)
found=0
while found<int(sys.argv[2]):
    L=[random.randint(0,60) for _ in range(random.randint(1,5))]
    b=bad_first(fx,tx,ty,L,3e5)
    if b is None: continue
    found+=1
    print(L,'bad at',b,'X halts',run(fx,L,1e8),'Y halts',run(fy,L,1e8),flush=True)
