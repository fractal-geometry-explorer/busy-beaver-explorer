# fuel_run.py TAPEFILE NEPISODES: the lattice length k and the big comb n are unknowns with no upper limit
# ("endless fuel"); everything else is concrete. Prints the structure in front of the big comb at every big episode.
import sys,time,os,re
from symload import *
from prefix_rule import isstart, showsegs
from rsum import comp
M=os.environ.get('M','1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA')
t,p,st=open(sys.argv[1]).read().split()
s=load(M,t,int(p),st); NE=int(sys.argv[2])
# step to the first episode start
s.use_loops=True
r=s.run(maxsteps=10**7,stop=isstart)
big=max((g for g in s.segs if g[0]=='B' and g[2] is not INF and len(g[1])==10),key=lambda g:lin(g[2]).k)
big[2]=Lin(0,{'n':1})
for g in s.segs:
    if g[0]=='B' and len(g[1])==23: g[2]=Lin(0,{'k':1})
# cut the tape after the big comb: anything beyond must never be touched
i=s.segs.index(big); del s.segs[i+1:]
s.lb={'n':0,'k':0}; t0=time.time()
for e in range(NE):
    print('%3d %5.0fs  %s   [n>=%d k>=%d]'%(e,time.time()-t0,comp(showsegs(s.segs[1:])),s.lb['n'],s.lb['k'])); sys.stdout.flush()
    s.seen={}; s.unroll(-1); s.lastreq=None
    try: r=s.run(maxsteps=10**9,stop=isstart)
    except Fail as ex: print('FAIL',ex); print(s.show(60)); break
    except Halt: print('HALT'); break
    if r!='stop': print(r,s.infinite); break
