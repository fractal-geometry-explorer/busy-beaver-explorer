"""Compare the recurrence of lean/Doubling.lean (structure Next) with the rules of nestsim.py on the real front.

    python3 py/doubling_check.py          gates 2 to 24, 6,000 cycles, a few seconds

For every crossing of a gate by the marker: words and flag just before it, and the visits since the last one.  A line
per pair of neighbours: gate, crossings, offset o between the two countings, and the mismatches of the
visits rule and of the words rule at that offset (0 0 wanted).  The last line is the flag rule."""
import sys
import cyclerun as c, nestsim
from nestsim import *
from collections import defaultdict
K=24
LOG=defaultdict(list)     # gate -> list of (n,f at crossing, ticks since last crossing)
gt=Gate.ticks; ft=Frontier.ticks
def gticks(self,t):
    self.cnt=getattr(self,'cnt',0)+t
    return gt(self,t)
def fticks(self,t):
    x=self.x
    if isinstance(x,c.Sink) : return c._marker_or_sink(self,t)
    if not isinstance(x,Gate): return ft(self,t)
    g=getattr(x,'gid',None); LOG[g].append((x.n,x.flag,getattr(x,'cnt',0)))
    self_c=ft(self,1); self.gid=g; self.cnt=0
    return self_c+(self.ticks(t-1) if t>1 else 0)
s=NestSim(state="A"); s.log=None
while not (s.moves>9000 and c.at_start(s)): s.move()
KEEP[0]=False
y=s.parse_nest([e[:] for e in s.R]).x.inner
for _ in range(400): y=c.one_cycle(y)[1]
y=c.truncate(y,K); x=y; g=2
while not isinstance(x,Counter):
    if isinstance(x,Gate): x.gid=g; x.cnt=0; g+=1; x=x.inner
    else: x=x.x
Gate.ticks=gticks; Frontier.ticks=fticks
N=6000
for i in range(N):
    y=c.one_cycle(y)[1]
    if i%50==0: y=c.truncate(y,K)
bad=tot=wrong=pairs=0
for j in range(2,K):
    A=LOG[j]; B=LOG[j+1]
    n=[r[0] for r in A]; f=[r[1] for r in A]; a=[(p+q)%2 for p,q in zip(n,f)]; t=[r[2] for r in A[1:]]
    # own gate: f and a
    for i in range(1,len(A)-1):
        tot+=1; bad+= f[i+1]!=(1+a[i]+t[i])%2
    if j<K-1:
        nb=[r[0] for r in B]; ab=[(p+q)%2 for p,q,_ in B]; tb=[r[2] for r in B[1:]]
        # alignment: block i of B starts after crossing i+o of A
        res=[]
        for o in range(-2,3):
            e=e2=0;m=0
            for i in range(3,min(len(A),len(B))-5):
                m+=1; h=i+o
                e+= 2*tb[i]!=t[h]+n[h+1]+a[h+1]-3*a[h]-1
                e2+= nb[i+1]-nb[i]!=ab[i]-a[h+1]
            res.append((o,e,e2,m))
        o,e,e2,m=min(res,key=lambda r:(r[1]+r[2],abs(r[0])))
        wrong+=e+e2; pairs+=1
        print(f"gates {j}, {j+1}: {m} crossings, offset {o}, mismatches {e} {e2}")
print(f"flag rule: {bad} mismatches in {tot}")
print("ALL EQUAL" if pairs==K-3 and wrong+bad==0 else "DIFFERENT")
sys.exit(wrong+bad>0)
