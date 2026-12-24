"""1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF: what the block at the right end gains and loses per wall visit.

Runs the move table of runsim.py.  A wall visit is counted each time the tape ends `N 1 5` (runs of 1s) after
move A 00 at the right end.  Between two visits the script follows the gap left of the block and counts every
move that takes the first cell off the block (A 11 = bounce, A 101 = pass, D gap).  Prints
  - (change of N from one visit to the next, cells lost in between, tracking lost?) with counts,
  - the moves that took cells, and the last N,
  - the order of those moves within one visit, with counts,
  - for each visit: (run before the gap when B leaves, the run x left of it as x if x <= 4 else x mod 4,
    whether the run after that is a single 1, cells lost) with counts.

    python3 budget.py [STEPS]      (10^8 plain steps: 35 s)
"""
from runsim import *
from collections import Counter
import sys
t = defaultdict(int); p = 0; q = 'A'; done=0; hi=0
STEPS=int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 8
cyc=Counter(); cur=[]; lastN=None; minratio=9; rec=[]
def tail():
    global hi
    while t[hi+1] or t[hi+2]: hi+=1
    k=hi; runs=[]
    while len(runs)<4:
        while not t[k]: k-=1
        e=k
        while t[k]: k-=1
        runs.append(e-k)
    return runs[::-1]
g=None  # gap left of N
ero=0; names=Counter(); lost=False; curx=None; XC=Counter(); seq=[]; pats=Counter()
while done<STEPS:
    op=p; oq=q
    r=macro(t,p,q)
    name,p,q,n=r; done+=n
    if g is not None and oq=='B' and op==g and name=='B gap' and curx is None:
        k=g-1; rr=[]
        while len(rr)<3:
            e=k
            while t[k]: k-=1
            rr.append(e-k); k-=1
        curx=tuple(rr)
    if g is not None and (t[g]!=0 or t[g+1]!=1):
        if t[g]==1 and t[g+1]==0:
            ero+=1; names[name]+=1; g+=1; seq.append(name[2:])
        elif t[g]==1 and t[g+1]==1 and name=='F fill':
            pass
        else:
            names['LOST '+name]+=1; g=None; lost=True
    if name=='A 00' and p>hi-3 and done>100_000:
        runs=tail()
        if runs[-2:]==[1,5]:
            N=runs[-3]
            if lastN is not None: cyc[(N-lastN,ero,lost)]+=1
            lost=False; pats[' '.join(seq)]+=1; seq=[]
            if curx: XC[(curx[0], curx[1]%4 if curx[1]>4 else curx[1], 'y1' if curx[2]==1 else 'y+', ero)]+=1
            curx=None
            lastN=N; ero=0
            g=hi-8-N
            assert t[g]==0 and t[g+1]==1, (runs,g)
print(sorted(cyc.items())); print(names, lastN); print(pats.most_common())
for k in sorted(XC): print(k, XC[k])
