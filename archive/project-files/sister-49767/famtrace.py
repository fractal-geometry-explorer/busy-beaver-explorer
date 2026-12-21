"""Run one transducer step from a clean configuration  1 X <suf> 00 D> H V 1  (X the rest digits, V the down-counter)
with tick phases accelerated (counters.py jumps), and list its events: passes (RLE tape before/after) and phases."""
import sys, re
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
from rebuild import Rebuilder
import passes2
rb=passes2.rb
HD=("0110101","0110111")
SUFS={'','0','1','000','001','0000','0001','1000','1001','10','11'}
def build(X, suf, H, V, nv):
    """X: bits of the rest, lowest first (top bit = sentinel 1 is added)"""
    left="1"+"".join("00001" if b else "00000" for b in reversed(X))+suf
    right=H+"".join("01" if (V>>i)&1 else "11" for i in range(nv))+"1"
    tape=left+"00"+right
    return rb.setup(tape,len(left)+2)
def clean(c):
    """(digits q left, suffix, header, V, nv) if c is at a clean visit"""
    if c.state!=3: return None
    g=c.get; p=c.pos
    H="".join(str(g(p+i)) for i in range(7))
    if H not in HD or g(p-1) or g(p-2): return None
    lo=c.lo
    while g(lo)==0: lo+=1
    hi=c.hi
    while g(hi)==0: hi-=1
    L="".join(str(g(i)) for i in range(lo,p-2))
    if not L.startswith("1"): return None
    body=L[1:]; r=len(body)%5; suf=body[len(body)-r:] if r else ''
    if suf not in SUFS: return None
    ws=[body[i:i+5] for i in range(0,len(body)-r,5)]
    if any(w not in("00000","00001") for w in ws): return None
    Rr="".join(str(g(i)) for i in range(p+7,hi+1))
    if len(Rr)%2!=1 or Rr[-1]!='1': return None
    pr=[Rr[i:i+2] for i in range(0,len(Rr)-1,2)]
    if any(x not in("01","11") for x in pr): return None
    V=sum(1<<i for i,x in enumerate(pr) if x=="01")
    X=[w=="00001" for w in reversed(ws)]
    return (X,suf,H,V,len(pr))
def step(X,suf,H,V,nv,maxsteps=10**8,log=None):
    c=build(X,suf,H,V,nv); first=True; ev=[]; t0=0
    while True:
        k=c.step_to_S(maxsteps)
        if c.halted: return ('HALT',ev)
        if k>=maxsteps: return ('STUCK',ev)
        cl=clean(c)
        if cl and not first and cl[0]==X[len(X)-len(cl[0]):]:
            return (cl,ev,c.steps)
        first=False
        mt=c.match()
        if mt and mt[0]=='tick':
            _,lc,key,VV,nb=mt
            if log: log(('phase_start',c.steps,lc[0],lc[1],VV,passes2.snap(c,2)))
            j=c.jump(lc,key,VV,nb)
            ev.append(('phase',lc[0],lc[1],j))
            if log: log(('phase_end',c.steps,j,passes2.snap(c,2)))
if __name__=="__main__":
    suf=sys.argv[1]; H=HD[int(sys.argv[2])]; digs=sys.argv[3]   # digits top..low
    X=[d=='1' for d in reversed(digs)]+[True,False,True,True,False,True,False,False,True,True]
    V=int(sys.argv[4]) if len(sys.argv)>4 else 0x5a5a5a5a5a5a5a5b; nv=V.bit_length()+3
    r=step(X,suf,H,V,nv,log=print)
    print(r[0][1:3] if isinstance(r[0],tuple) else r[0], 'q=',len(X)-len(r[0][0]) if isinstance(r[0],tuple) else '', r[1])
    if isinstance(r[0],tuple):
        D=(1<<nv)-V; D2=(1<<r[0][4])-r[0][3]; print("dn",r[0][4]-nv,"e",D2-(D<<(r[0][4]-nv)))
