"""Glider births and close pairs of 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB in the exact particle model.

usage (from the repository root): python3 holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/births.py RETURNS
One line per birth (B: return, what made the return odd, gaps in words from the new glider to the next ones, returns
since the previous birth) and per start of a close pair (P: a gap of at most 6 words).  35 million returns take about
20 minutes.
"""
import os
import sys,time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import particles as P
R=int(float(sys.argv[1]))
c=P.parse_return(P.returns_lines(False,10**6)[P.FIRST]); last=None; inpair=False
for r in range(1,R+1):
    c=P.step(c)
    cls=P.clusters_of(c['body'])[:-1]
    starts=[cl[0][0] for cl in cls]; ends=[cl[-1][0]+cl[-1][1]+max(cl[-1][2],0) for cl in cls]
    gaps=[(starts[k+1]-ends[k])//10 for k in range(len(cls)-1)]
    if c['odd']:
        print('B',r,c['src'],'first gaps',gaps[:4],'from lo',(starts[0]-c['lo'])//10 if starts else None, 'since',None if last is None else r-last); last=r
    pr=[k for k,g in enumerate(gaps) if g<=6]
    if pr and not inpair: print('P',r,'idx',pr,'n',len(cls),'shapes',[P.shape(P.render(cls[k])) for k in (pr[0],pr[0]+1)],'gaps',gaps[max(0,pr[0]-1):pr[0]+3])
    inpair=bool(pr)
