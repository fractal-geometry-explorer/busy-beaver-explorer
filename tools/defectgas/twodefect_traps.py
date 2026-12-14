# Every arrangement of one or two defects (doubled cell, triple, four cells) at background indices < N right of the primed
# pair; the head starts far right, crosses them and reaches the pair in the turning phase T.  Lists the halting ones and
# says whether each halt comes after the excursion reached the head's starting point (its origin).
# usage: python3 twodefect_traps.py MACHINE T L|R N
# Exhaustive synthetic merges: primed pair 0011 then background; defects (doubled cell, or 4-cell run) at background
# indices i (and j); head from far right in every phase reaching the pair in the turning phase T; record halts.
import sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from tm import parse
M,T0,dirc,N=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4])
T=parse(M)
if dirc=='R': T={k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
Tn='ABCDEF'.index(T0)
def build(dups,R=N+40,L=60):
    t=[]; v=0
    for i in range(L): t.append(v); v^=1
    if t[-1]!=1: t.append(1)
    base=len(t); t+=[0,0,1,1]; v=0; pos={}
    for i in range(R):
        if i in dups: pos[i]=len(t)
        t.append(v)
        for k in range(dups.get(i,0)): t.append(v)
        v^=1
    return t,base+4,pos
def sim(dups):
    t0,hc,pos=build(dups); outs=[]
    for s in range(6):
      for j in range(4):
        t=list(t0); p=len(t)-12+j; st=s; ok=True; start=p
        for n in range(20000):
            tr=T[(st,t[p])]
            if tr is None or tr[1]!=-1: ok=False; break
            w,d,ns=tr; t[p]=w; p+=d; st=ns
            if p==hc: break
        if not ok or p!=hc or st!=Tn: continue
        res='?'; turns=0; ld=-1; reach=p
        for n in range(100000):
            tr=T[(st,t[p])]
            if tr is None: res='HALT'; break
            w,d,ns=tr
            if d!=ld: turns+=1; ld=d
            t[p]=w; p+=d; st=ns; reach=max(reach,p)
            if p>len(t)-3: res='leaves'; break
            if p<hc-15: res='left'; break
        if res=='HALT': res='HALT after reaching the origin' if reach>=start-1 else 'HALT short of the origin'
        outs.append((res,turns,'ABCDEF'[s],j))
    return outs
kinds=[1,2,3]
import itertools
H=[]
for i in range(1,N):
    for ki in kinds:
        o=sim({i:ki})
        if any(r.startswith('HALT') for r,*_ in o): H.append(((i,ki),))
for i in range(1,N):
  for j in range(i+1,N):
    for ki in kinds:
      for kj in kinds:
        o=sim({i:ki,j:kj})
        if any(r.startswith('HALT') for r,*_ in o): H.append(((i,ki),(j,kj)))
print(len(H),'halting arrangements;', sum(1 for h in H if 'short' in str(sim(dict(h)))), 'of them halt with the excursion short of the origin')
for h in H: print(h)
