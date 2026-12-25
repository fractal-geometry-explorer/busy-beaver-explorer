"""Write starting values for c/drifts.cpp: gates 2 to 33 of the real front at matching crossings, from nestsim.py.

    python3 py/front_values.py > py/front_values.txt
"""
import sys
import cyclerun as c, nestsim
from nestsim import *
from collections import defaultdict
K=34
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
N=40
for i in range(N): y=c.one_cycle(y)[1]
# aligned start: index i0 of gate 2, offset per pair
idx=20; out=[]
for j in range(2,K):
    A=LOG[j]
    if j==2: pos=idx
    else:
        B=A; A=LOG[j-1]
        for o in (0,1,-1,2,-2):
            ok=True
            for i in range(6,len(B)-6):
                h=i+o; a=lambda r:(r[0]+r[1])%2
                if h+1>=len(A) or h<0: continue
                if 2*B[i+1][2]!=A[h+1][2]+A[h+1][0]+a(A[h+1])-3*a(A[h])-1 or B[i+1][0]-B[i][0]!=a(B[i])-a(A[h+1]): ok=False;break
            if ok: pos-=o; break
        else: print("no offset",j,file=sys.stderr); break
    r=LOG[j][pos]; out.append((r[0],(r[0]+r[1])%2,LOG[j][pos+1][2]))
print("# gates 2 to 33 at one crossing each (about cycle 420), from the rules of nestsim.py: words, (words + flag) mod 2, visits before the next crossing")
for r in out: print(*r)
