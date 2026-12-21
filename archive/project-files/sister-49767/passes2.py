"""Compressed tape at each phase boundary of exact rebuilds: words of the left counter at the current gap alignment
(run-length), header, pairs of V (run-length), what follows V."""
import sys, random, re
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
from rebuild import Rebuilder
import counters
import map as Mp
M="1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB"
rb=Rebuilder(M)
def rle(items):
    out=[]; 
    for x in items:
        if out and out[-1][0]==x: out[-1][1]+=1
        else: out.append([x,1])
    return " ".join(f"{a}" if b==1 else f"({a})^{b}" for a,b in out)
def snap(c, gaplen=2):
    g=c.get; lo=c.lo; hi=c.hi
    while g(lo)==0 and lo<c.pos: lo+=1
    while g(hi)==0 and hi>c.pos: hi-=1
    q=c.pos-gaplen
    left=[]; i=q
    while i-5>=lo:
        left.append("".join(str(g(i-5+t)) for t in range(5))); i-=5
    head="".join(str(g(t)) for t in range(lo,i))
    left=list(reversed(left))
    r=c.pos+7; pairs=[]
    while r+1<=hi:
        w=f"{g(r)}{g(r+1)}"
        pairs.append(w); r+=2
    tail="".join(str(g(t)) for t in range(r,hi+1))
    H="".join(str(g(c.pos+t)) for t in range(7))
    return f"[{head}] {rle(left)} {'0'*gaplen} D>{H} {rle(pairs)} [{tail}]"
def phases(H,n,N,show=print):
    def tr(c,lc,key,V,nb):
        show(f"t={c.steps:<8} L={lc[0]} U={lc[1]} V={V if V<10**6 else '2^~%d'%V.bit_length()} | "+snap(c,len(key[0])))
    return rb.rebuild(H,n,N,trace=tr)
if __name__=="__main__":
    if sys.argv[1]=='r':
        random.seed(int(sys.argv[2])); B=int(sys.argv[3])
        H=random.choice(Mp.HDR); N=random.getrandbits(B)|(1<<B); n=B+1
    else:
        H=sys.argv[1]; n=int(sys.argv[2]); N=int(sys.argv[3],0)
    print(H,n,bin(N),Mp.walk(Mp.HDR.index(H),N))
    r=phases(H,n,N); print(r[0], r[2] if r[0]=='OK' else '')
