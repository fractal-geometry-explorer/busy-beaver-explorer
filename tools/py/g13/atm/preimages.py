"""Halting round starts among all small states, and what leads to them.  Takes every list of 2 to 5 blocks (each at
least 1) with total at most T, plays rounds with atm.py, and prints the states that halt within six rounds (the
twin halts when a sweep crosses into a block of one cell), those of them whose later blocks are all at least 3, and
how many states of the set have one of these as the next round start (searched backwards, up to eight rounds).

usage: preimages.py <0|1> <T>     (T = 36: one minute; T = 42: two minutes)"""
import collections
import sys

import atm

mi = int(sys.argv[1]); T = int(sys.argv[2]); K = 5
P = atm.MACHINES[list(atm.MACHINES)[mi]]


def round1(B0,cap=4000):
    S=[];frame=False;B=list(B0);mv=0
    try:
        while True:
            if frame and S[-1][0]>=4 and len(B)>=2 and B[0]>=1 and B[1]>=1:
                j=S[-1][0]//2-1; S[-1][0]-=2*j; B[0]+=j; B[1]+=3*j; continue
            mv+=1
            if mv>cap: return 'cap'
            _,frame,_=atm.step(S,frame,B,P)
            if not S and not frame: return tuple(B)
    except atm.Degenerate as e: return 'halt' if 'crossing into' in str(e) else 'out'
def comps(total,k,first=True):
    if k==0:
        yield (); return
    for x in range(1,total-(k-1)+1):
        for r in comps(total-x,k-1,False): yield (x,)+r
U=set()
for k in range(2,K+1):
    for c in comps(T,k): U.add(c)
U=sorted(U); print('states with 2 to 5 blocks, total at most',T,':',len(U),flush=True)
img={u:round1(u) for u in U}
def fate(u,n=6):
    v=u
    for i in range(n):
        v=img[v] if v in img else round1(v)
        if isinstance(v,str): return v,i+1
    return 'alive',n
halts={}
for u in U:
    f,i=fate(u)
    if f=='halt': halts[u]=i
I=lambda u: all(x>=3 for x in u[1:])
print('halt within 6 rounds:',len(halts),'; of them with later blocks >= 3:',sum(1 for u in halts if I(u)),'; by rounds to the halt:',sorted(collections.Counter(halts[u] for u in halts if I(u)).items()))
HI=sorted((u for u in halts if I(u)),key=lambda u:(halts[u],sum(u)))
print('examples',[(u,halts[u]) for u in HI[:12]])
print('two-block:',[(u,halts[u]) for u in HI if len(u)==2][:10],'three-block:',[(u,halts[u]) for u in HI if len(u)==3][:10])
pre=collections.defaultdict(list)
for u,v in img.items():
    if not isinstance(v,str): pre[v].append(u)
# predecessors (inside the universe) of the halting states with later blocks >= 3
seen=set(HI); front=list(HI); d=0
while front and d<8:
    d+=1; nxt=[]
    for h in front:
        for p in pre.get(h,[]):
            if p not in seen: seen.add(p); nxt.append(p)
    print('  one more round back, level',d,': new states',len(nxt),'with later blocks >= 3:',sum(1 for p in nxt if I(p)),sorted((p for p in nxt if I(p)),key=sum)[:5])
    front=nxt
nopre=sum(1 for h in HI if not pre.get(h))
print('halting states (later >= 3) with no predecessor at all in the universe:',nopre,'of',len(HI))
