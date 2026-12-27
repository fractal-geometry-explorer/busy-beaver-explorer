"""Glider births, close pairs and close triples of 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF, in the exact particle
model of its mirror image (holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/particles.py, option mirror: the
same model started from this machine's returns).

usage (from the repository root): python3 holdouts/1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF/py/close.py RETURNS
Lines: B (a birth: return, what made the return odd, gaps in words from the new glider to the next ones, returns since
the previous birth), P (start of a close pair: a gap of at most 6 words), T (start of a close triple: two consecutive
gaps of at most 6 words), S (progress), END.  35 million returns take about 20 minutes.
"""
import os
import sys,time,json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB', 'py'))
import particles as P
R=int(float(sys.argv[1])); G=6
c=P.parse_return(P.returns_lines(True,10**6)[P.FIRST]); last=None; inpair=False; inep=False; t0=time.time()
for r in range(1,R+1):
    c=P.step(c)
    cls=P.clusters_of(c['body'])[:-1]
    starts=[cl[0][0] for cl in cls]; ends=[cl[-1][0]+cl[-1][1]+max(cl[-1][2],0) for cl in cls]
    gaps=[(starts[k+1]-ends[k])//10 for k in range(len(cls)-1)]
    if c['odd']:
        print('B',r,c['src'],'first gaps',gaps[:4],'since',None if last is None else r-last); last=r
    pr=[k for k,g in enumerate(gaps) if g<=G]
    if pr and not inpair: print('P',r,'gaps',gaps[max(0,pr[0]-1):pr[0]+3])
    inpair=bool(pr)
    tri=[k for k in range(len(gaps)-1) if gaps[k]<=G and gaps[k+1]<=G]
    if tri and not inep: k=tri[0]; print('T',r,[P.shape(P.render(cls[j])) for j in (k,k+1,k+2)],gaps[k],gaps[k+1])
    inep=bool(tri)
    if r%5000000==0: print('S',r,len(cls),round(time.time()-t0),flush=True)
print('END',R,len(cls),round(time.time()-t0))
