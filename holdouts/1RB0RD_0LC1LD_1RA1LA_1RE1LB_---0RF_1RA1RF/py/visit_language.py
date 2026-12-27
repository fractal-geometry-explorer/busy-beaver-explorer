"""1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF: do the tapes seen at wall visits form a set that a visit maps into itself?

1. Runs the move table for STEPS plain steps and stores the tape left of the block, as runs clipped at 12, each
   time a visit ends (B on the gap left of the block); kept in tapes.pkl in the current directory.
2. S = all n consecutive runs seen, E = all endings (last d runs) seen.  Each round builds M random tapes of 260
   runs backwards from a random real ending, each further run drawn among those S allows (weighted by counts),
   puts a block of 60 behind it and runs one whole visit.  Reports visits that cost more than 4 cells, halt or
   do not end, and the new patterns and endings of the tape after the visit; these are added for the next round.
   Samples in which the head comes within 60 cells of the left end of the random tape are dropped ("too deep").

    python3 visit_language.py STEPS n d ROUNDS M      (1e9 3 4 7 2500: 4 + 13 minutes)
"""
import sys, random, pickle, os
from collections import defaultdict, Counter
from runsim import macro
CL=12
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
                    elif cur: runs.append(min(cur,CL)); cur=0
                out.append(runs)
    return out
if not os.path.exists('tapes.pkl'):
    pickle.dump(collect(int(float(sys.argv[1]))),open('tapes.pkl','wb'))
TAPES=pickle.load(open('tapes.pkl','rb'))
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
                    elif cur: out.append(min(cur,CL)); cur=0
                return (N+4-(j-op-1), out, lo-off)
    return ('timeout',None,lo-off)
random.seed(5); n=int(sys.argv[2]); d=int(sys.argv[3]); R=int(sys.argv[4]); M=int(sys.argv[5])
S=Counter(); E=Counter()
for r in TAPES:
    for i in range(len(r)-n+1): S[tuple(r[i:i+n])]+=1
    E[tuple(r[-d:])]+=1
for rnd in range(R):
    pred=defaultdict(list)
    for g,c in S.items(): pred[g[1:]].append((g[0],c))
    EL=list(E.elements()); res=Counter(); newS=Counter(); newE=Counter(); tot=0; bad=[]
    for _ in range(M):
        r=list(random.choice(EL))
        while len(r)<260:
            o=pred.get(tuple(r[:n-1]))
            if not o: break
            r.insert(0, random.choices([a for a,_ in o],[c for _,c in o])[0])
        if len(r)<260: res['dead end']+=1; continue
        v=visit(r)
        if v[2]<60: res['too deep']+=1; continue
        tot+=1
        if v[0] in ('halt','timeout'): res[v[0]]+=1; bad.append((v[0],r[-12:])); continue
        cost,new,_=v
        if cost>4: res['cost>4']+=1; bad.append((cost,r[-14:]))
        e=tuple(new[-d:])
        if e not in E: newE[e]+=1
        for i in range(len(new)-n+1):
            g=tuple(new[i:i+n])
            if g not in S: newS[g]+=1
    print('round',rnd,'patterns',len(S),'endings',len(E),'samples',tot,dict(res),'new patterns',len(newS),'new endings',len(newE),bad[:3],flush=True)
    for g in newS: S[g]+=1
    for e in newE: E[e]+=1
