"""Segment-level closure test for the G13 stop-point macro (README, "Towards an invariant", 18 December).

Abstract stop point: the left part as its sequence of pair runs P_n and single cells (0 marks, 1 seams), every
block on the right, with each number exact below T and otherwise "big" with its residue mod 4.  Successors are
found by running the macro step (tools/py/bbtools/stopmacro.py, whose templates are in lean/Templates.lean) on a few
concrete representatives of each abstract state.  Exploratory, not sound: a big value is sampled, not symbolic.
Starts from the abstractions of the real stop points up to INITSTEPS and stops at MAXSTATES.

usage: python3 segclosure.py MACHINE T MAXSTATES INITSTEPS
       python3 segclosure.py 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA 8 400000 1e6
"""
import sys,re,collections,time
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../tools/py'))
from bbtools.stopmacro import StopMacro
M=sys.argv[1]; T=int(sys.argv[2]); MAXN=int(sys.argv[3]) if len(sys.argv)>3 else 200000
sm=StopMacro(M, exclude00=M.endswith("1RA0RE"))
MOD=4
def absn(n): return n if n<T else ('B', n%MOD)
def parseL(L):
    s="".join(map(str,L)); out=[]
    for m in re.finditer(r"(?:10)+|0|1", s):
        g=m.group()
        out.append(('P',absn(len(g)//2)) if len(g)>=2 else g)
    return tuple(out)
def absR(R): return tuple(absn(b) for b in R)
def reps(a, k):
    if isinstance(a,int): return [a]
    r=a[1]; base=T+((r-T)%MOD)
    return [base+MOD*j for j in range(k)]
import itertools,random
def concretes(state, k=3, cap=12):
    Ls,Rs=state
    slots=[x[1] for x in Ls if isinstance(x,tuple)]+list(Rs)
    choices=[reps(a,k) for a in slots]
    combos=list(itertools.product(*choices))
    random.seed(len(combos))
    if len(combos)>cap: combos=[tuple(c[0] for c in choices), tuple(c[-1] for c in choices)]+random.sample(combos,cap-2)
    for c in combos:
        it=iter(c); L=[]
        for x in Ls:
            if isinstance(x,tuple): L+= [1,0]*next(it)
            else: L.append(int(x))
        R=[next(it) for _ in Rs]
        yield L,R
def fmt(st):
    Ls,Rs=st
    f=lambda a: str(a) if isinstance(a,int) else 'B%d'%a[1]
    return ' '.join(('P'+f(x[1])) if isinstance(x,tuple) else x for x in Ls)+' | '+' '.join(f(b) for b in Rs)
# init from real run
n,L,R=sm.first_stop(); init=set()
cnt=0
while n<float(sys.argv[4] if len(sys.argv)>4 else 1e7):
    init.add((parseL(L),absR(R)))
    L,R,st,key=sm.step(L,R); n+=st
print('init states',len(init))
seen={s:None for s in init}; work=collections.deque(init); halts=[]; probs=collections.Counter(); t0=time.time()
while work and len(seen)<MAXN:
    s=work.popleft()
    for L,R in concretes(s):
        try:
            L2,R2,st,key=sm.step(L,R)
        except Exception as e:
            probs[repr(e)[:80]]+=1; continue
        if L2 is None:
            halts.append(s); continue
        if len(R2)>8 or len(L2)>400:
            probs['too long']+=1; continue
        s2=(parseL(L2),absR(R2))
        if s2 not in seen:
            seen[s2]=s; work.append(s2)
print('states',len(seen),'open',len(work),'halts',len(halts),'time %.0f'%(time.time()-t0))
for k,v in probs.most_common(5): print(' prob',v,k)
for h in halts[:3]:
    print('HALT path:'); x=h; i=0
    while x is not None and i<25: print('   ',fmt(x)); x=seen[x]; i+=1
C=collections.Counter((len(s[0]),len(s[1])) for s in seen)
print(sorted(C.items())[:40])
import random
for s in random.sample(list(seen),15): print(fmt(s))
