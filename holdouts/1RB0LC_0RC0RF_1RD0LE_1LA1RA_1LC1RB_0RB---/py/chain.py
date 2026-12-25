"""The front gates of 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---, from one used-up gate to the next.

    python3 py/chain.py K MOD SECONDS        for instance 14 8192 110

Between two such events every front gate repeats exactly, up to a constant change of its length per period
(decode/NOTES.md, "The chain of used-up gates").  The program
  1. follows the first K gates cycle by cycle (cyclerun.py) until the periods show, and prints change/period;
  2. skips whole periods to shortly before the first gate runs out;
  3. puts copies of MOD to 2 MOD words, equal mod MOD, in place of the long gates and plays the event with the general
     simulator (NestSim), a used-up gate included;
  4. gives the gates their real lengths back (the two neighbours of the used-up gate are one gate now) and repeats.
An event costs two gates, so K gates last for about K/2 events.

This is computation, not proof: the periods are observed over a few periods, and the short copies are justified only by
runs with different MOD agreeing.  The last gate followed is not reliable after an event, and MOD must grow
with K (2^(K-1) or more); trust a line only where two settings agree.  Nothing is said about the gates behind the K-th.
"""
import copy
import sys
import time
import cyclerun as c, numpy as np
from nestsim import *
from math import lcm
K=int(sys.argv[1]); MOD=int(sys.argv[2]); T=float(sys.argv[3]); T0=time.time()
def gates(y):
    o=[]
    while True:
        if isinstance(y,Gate): o.append(y); y=y.inner
        elif isinstance(y,(Frontier,Phase)): y=y.x
        elif isinstance(y,Counter): return o
        else: return None
tr=c.truncate
def hasop(x):
    n=0
    while n<=K:
        if isinstance(x,Opaque): return True
        if isinstance(x,Gate): x=x.inner; n+=1
        elif isinstance(x,(Frontier,Phase)): x=x.x
        else: return False
    return False
c.truncate=lambda x,k: x if hasop(x) else tr(x,k)
s=NestSim(state="A"); s.log=None
while not (s.moves>9000 and c.at_start(s)): s.move()
k=0
while k<400: k+=c.fast(s,400-k,1e18)[0]
c.Frontier.ticks=c._marker_or_sink; c.FRONT[0]=K
def nest(): return s.parse_nest([e[:] for e in s.R]).x.inner
def put(y):
    del s.R[:]; s.write(s.R,Phase(2,Gate(633,0,y)).tokens(),"R")
y=tr(nest(),K); put(y)
real=[g.n for g in gates(y)]; off=[0]*len(real)
def one():
    d,why=c.fast(s,1,1e18)
    if why:
        s.move()
        while not c.at_start(s):
            s.move()
            if time.time()-T0>T: print("time up inside an event"); sys.exit()
    return why
def sm(n,keep):
    if n<keep: return n
    return n%MOD+MOD
while time.time()-T0<T:
    y=nest(); G=gates(y); real=[g.n+o for g,o in zip(G,off)]
    # measure on short copies, all gates long
    m=len(G)
    z=y
    for g,r in zip(G,real): g.n=r
    KEEP[0]=False; R=[]
    P=3*2**max(m-3,2); N=3*P+200
    for i in range(N):
        z=c.one_cycle(z)[1]
        if i%50==0: z=tr(z,m)
        R.append([g.n for g in gates(z)[:m]])
    k+=N; y=tr(z,m); G=gates(y); real=[g.n for g in G][:m]
    KEEP[0]=True
    b0=R[0]; R=np.array([[x-w for x,w in zip(r,b0)] for r in R],dtype=np.int64); D=np.diff(R,axis=0)
    per=[];ch=[]
    for g in range(m):
        x=D[P//2+100:,g]; p=next((p for p in sorted([2**i for i in range(20)]+[3*2**i for i in range(20)]) if p<=len(x)//2 and (x[p:]==x[:-p]).all()),None)
        per.append(p); ch.append(int(x[:p].sum()) if p else None)
    print(f"cycle {k}: real lengths",[r if r<10**15 else '%.2g'%r for r in real]); print("   change/period",[f"{a}/{p}" for a,p in zip(ch,per)],flush=True)
    good=0
    while good<m and per[good]: good+=1
    if good<m:   # drop gates without a clear period
        m=good
    cand=[(real[i]*per[i]/-ch[i],i) for i in range(m) if ch[i]<0]
    if not cand: print("no shrinking gate among the first",m+1); break
    cand.sort(); i=cand[0][1]; L=lcm(*per[:m])
    q=int(max(0,(real[i]-250)//(-ch[i]*(L//per[i]))))
    print(f"   gate {i+2} runs out next, near cycle {k+cand[0][0]:.6g}; next after it: "+", ".join(f"gate {j+2} at {k+t:.3g}" for t,j in cand[1:4]),flush=True)
    y=tr(y,m); G=gates(y)[:m]
    real=[real[j]+q*ch[j]*(L//per[j]) for j in range(m)]; k+=q*L
    small=[sm(r,3000 if j==i else 0) for j,r in enumerate(real)]
    for g,a in zip(G,small): g.n=a
    off=[r-a for r,a in zip(real,small)]
    c.FRONT[0]=m; K=m; put(y)
    # through the event
    last=None; nb=0; lo=10**9; h=len(s.R)
    while True:
        g=gates(nest()); 
        if g is not None and len(g)==m-2 and last and k-last>20: break
        w=one(); k+=1
        g2=gates(nest())
        if g2 is not None and len(g2)>=m: lo=min([lo]+[a.n+off[j] for j,a in enumerate(g2[:m]) if j!=i and len(g2)==m])
        if w: last=k; nb+=1; lastw=w
        if last and k-last>400: print("not merged?",c.shape(nest())); sys.exit()
        if time.time()-T0>T: print("time up",k,c.shape(nest())); sys.exit()
    print(f"   gate {i+2} gone, last short-gate cycle {last} ({nb} of them), no halt; smallest other gate {lo}; {time.time()-T0:.0f}s; now {c.shape(nest(),20)}",flush=True)
    g=[a.n for a in gates(nest())]
    join=off[i-1]+off[i+1] if i+1<m else None
    if join is None: print("last known gate died"); break
    off=off[:i-1]+[join]+off[i+2:]
    if abs(g[i-1]-(small[i-1]+small[i+1]))>200: print("   merge check:",g[i-1],small[i-1],small[i+1])
    K=m-2; c.FRONT[0]=K
    y=nest(); 
