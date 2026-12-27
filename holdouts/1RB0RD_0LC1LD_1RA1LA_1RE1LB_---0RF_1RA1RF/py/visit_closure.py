"""1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF: closing the set of visit-end tapes under one visit.  It does not close.

Like visit_language.py (same tapes, same visit), with three changes: runs over 13 are kept by parity (12 or 13),
every further run of a random tape is drawn uniformly among the allowed ones (not by frequency), and every new
pattern or ending that a visit produces is followed up at once with K tapes that contain it.  Rounds go on for
SECONDS seconds; a round with nothing to follow up draws 1,500 random tapes.

    python3 visit_closure.py STEPS n d SECONDS K      (1e9 3 4 300 25; tapes are kept in tapes2.pkl)
"""
import sys, random, pickle, os, time
from collections import defaultdict, Counter
from runsim import macro
def clip(r): return r if r<=13 else (12 if r%2==0 else 13)
def collect(STEPS):
    t=defaultdict(int); p=0; q='A'; done=0; out=[]
    lo=0
    while done<STEPS:
        op,oq=p,q
        name,p,q,k=macro(t,p,q); done+=k
        if p<lo: lo=p
        if oq=='B' and name=='B gap' and t[op+1] and t[op-1] and done>200000:
            j=op+1
            while t[j]: j+=1
            if j-op>12 and [t[j+i] for i in range(9)]==[0,1,0,1,1,1,1,0,0]:
                runs=[]; cur=0
                for i in range(lo-1,op+1):
                    if t[i]: cur+=1
                    elif cur: runs.append(clip(cur)); cur=0
                out.append(runs)
    return out
if not os.path.exists('tapes2.pkl'):
    pickle.dump(collect(int(float(sys.argv[1]))),open('tapes2.pkl','wb'))
TAPES=pickle.load(open('tapes2.pkl','rb'))
print(len(TAPES),'visit tapes')
def visit(runs, N=60):
    """one visit from B on the gap; returns (cost, new runs left of the gap, min head position in runs) or None"""
    cells=[]
    for r in runs: cells+= [1]*r+[0]
    off=50; t=defaultdict(int)
    for i,c in enumerate(cells): t[off+i]=c
    g=off+len(cells)-1
    for i in range(N): t[g+1+i]=1
    for i,c in enumerate([0,1,0,1,1,1,1]): t[g+1+N+i]=c
    end0=g+N+7; p=g; q='B'; lo=p; steps=0
    while steps<5_000_000:
        op,oq=p,q
        r=macro(t,p,q)
        if r is None: return ('halt',None,lo-off)
        name,p,q,k=r; steps+=k
        if p<lo: lo=p
        if oq=='B' and name=='B gap' and t[op+1] and t[op-1]:
            j=op+1
            while t[j]: j+=1
            if j-op>12 and [t[j+i] for i in range(9)]==[0,1,0,1,1,1,1,0,0] and j+7>end0+1:
                out=[]; cur=0
                for i in range(off-2,op+1):
                    if t[i]: cur+=1
                    elif cur: out.append(clip(cur)); cur=0
                return (N+4-(j-op-1), out, lo-off)
    return ('timeout',None,lo-off)
random.seed(7); n=int(sys.argv[2]); d=int(sys.argv[3]); TLIM=float(sys.argv[4]); K=int(sys.argv[5])
S=set(); E=set()
for r in TAPES:
    for i in range(len(r)-n+1): S.add(tuple(r[i:i+n]))
    E.add(tuple(r[-d:]))
S0=len(S); E0=len(E)
pred=defaultdict(set); suc=defaultdict(set)
def addS(g): S.add(g); pred[g[1:]].add(g[0]); suc[g[:-1]].add(g[-1])
for g in list(S): addS(g)
def extend_left(r, L=200):
    while len(r)<L:
        o=pred.get(tuple(r[:n-1]))
        if not o: return None
        r.insert(0, random.choice(sorted(o)))
    return r
def with_triple(g):
    for _ in range(40):
        r=list(g); j=random.randint(0,12)
        for s in range(60):
            if s>=j and len(r)>=d and tuple(r[-d:]) in E: break
            o=suc.get(tuple(r[-(n-1):]))
            if not o: r=None; break
            r.append(random.choice(sorted(o)))
        else: r=None
        if r: return extend_left(r)
    return None
def test(r, stats):
    v=visit(r)
    if v[2]<60: stats['too deep']+=1; return [],[]
    stats['visits']+=1
    if v[0] in ('halt','timeout'): stats[v[0]]+=1; BAD.append((v[0],r[-16:])); return [],[]
    cost,new,_=v
    if cost>4: stats['cost>4']+=1; BAD.append((cost,r[-16:]))
    ns=[tuple(new[i:i+n]) for i in range(len(new)-n+1) if tuple(new[i:i+n]) not in S]
    e=tuple(new[-d:]); ne=[e] if e not in E else []
    return ns,ne
BAD=[]; t0=time.time(); queueS=[]; queueE=[]; rnd=0; stats=Counter()
while time.time()-t0<TLIM:
    rnd+=1; newS=set(); newE=set()
    jobs=[('e',e) for e in queueE for _ in range(K)]+[('s',g) for g in queueS for _ in range(K)]
    if not jobs: jobs=[('r',None)]*1500
    for kind,x in jobs:
        if time.time()-t0>TLIM: break
        if kind=='e': r=extend_left(list(x))
        elif kind=='s': r=with_triple(x)
        else: r=extend_left(list(random.choice(sorted(E))))
        if r is None: stats['no tape']+=1; continue
        a,b=test(r,stats); newS.update(a); newE.update(b)
    for g in newS: addS(g)
    E.update(newE); queueS=sorted(newS); queueE=sorted(newE)
    print('round',rnd,'jobs',len(jobs),'triples',len(S),'(+%d)'%len(newS),'endings',len(E),'(+%d)'%len(newE),dict(stats),'t',int(time.time()-t0),flush=True)
print('start sizes',S0,E0,'bad',BAD[:6])
