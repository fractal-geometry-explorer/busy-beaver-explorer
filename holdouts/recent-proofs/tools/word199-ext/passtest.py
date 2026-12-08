"""Pass test for clock-and-word machines.
Within a phase: for consecutive visits (tick k -> k+1) the cells of W that change form a window [lo,hi].
If lo grows ~ linearly with the tick number and hi-lo stays bounded, the phase is ONE left-to-right pass of a
finite-window transducer over W (the Word199 'era' shape, with the clock = the pass position).
Phase end: best alignment shift of START(next) against END(prev) and the fraction of cells that agree.
usage: passtest.py MACHINE LOG10"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, sci
m=sys.argv[1]; lim=10**int(sys.argv[2])
h=Hybrid(m); g=h.c.g
prev=None; ph=[]
def win(a,b):
    n=max(len(a),len(b)); a=a+bytes(n-len(a)); b=b+bytes(n-len(b))
    d=[i for i in range(n) if a[i]!=b[i]]
    return (d[0],d[-1]) if d else None
def endstart(E,S):
    best=(-1,0)
    for d in range(-8,len(S)-len(E)+40):
        mt=sum(1 for j in range(len(E)) if 0<=d+j<len(S) and S[d+j]==E[j])
        best=max(best,(mt,d))
    return best
def report(ph):
    ws=[w for w in ph['wins'] if w]
    if not ws: return
    los=[w[0] for w in ws]; wid=[w[1]-w[0] for w in ws]
    mono=all(los[i]<=los[i+1] for i in range(len(los)-1))
    sl=(los[-1]-los[0])/max(1,len(los)-1)
    print(f"phase@{sci(ph['t0'])} |W|={ph['n0']} ticks={len(ph['wins'])} lo {los[0]}..{los[-1]} monotone={mono} "
          f"slope={sl:.2f} cells/tick maxwidth={max(wid)} medwidth={sorted(wid)[len(wid)//2]}",flush=True)
for t,L,W in h.visits(lim):
    if t=="HALT": print("HALT"); break
    if prev is None or L!=prev[1]+g:
        if ph:
            report(ph)
            if len(W)>60:
                mt,d=endstart(prev[2],W)
                print(f"   phase end: L={prev[1]} |E|={len(prev[2])} |S|={len(W)} shift={d} (L+{d-prev[1]}) agree={mt/len(prev[2]):.3f}",flush=True)
        ph={'t0':t,'n0':len(W),'wins':[]}
    else:
        ph['wins'].append(win(prev[2],W))
    prev=(t,L,W)
report(ph)
