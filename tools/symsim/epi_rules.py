# epi_rules.py TAPEFILE NEPISODES [sym]: runs from an edge visit; at each later edge visit (head steps off the left
# end onto the blank) prints the tape in blocks. With sym, every block right of the lattice with count >= SYMMIN
# gets a fresh unknown at each edge visit, so each printed step is a rule for all sizes above the printed bounds.
import sys,time,os
from symload import *
M=os.environ.get('M','1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA')
t,p,st=open(sys.argv[1]).read().split()
NE=int(sys.argv[2]); sym=len(sys.argv)>3
SYMMIN=int(os.environ.get('SYMMIN','100'))
s=load(M,t,int(p),st)
t0=time.time()
def symbolize(sim):
    lb={}; wit={}; i=0
    for g in sim.segs:
        if g[0]=='B' and g[2] is not INF:
            x=lin(g[2]).k
            if len(g[1])==23: g[2]=Lin(0,{'k':1}); lb['k']=0; wit['k']=x
            elif x>=SYMMIN: v='n%d'%i; i+=1; g[2]=Lin(0,{v:1}); lb[v]=0; wit[v]=x
    sim.lb=lb; sim.wit=wit; sim.ub={}; sim.cons=[]; sim.sublog=[]; sim.start=[list(g) for g in sim.segs]
def conc(sim):
    env={v:Lin(x) for v,x in sim.wit.items()}
    for g in sim.segs:
        if g[0]=='B' and g[2] is not INF: g[2]=lin(g[2]).subst(env)
    sim.wit=None; sim.lb={}; sim.ub={}; sim.cons=[]; sim.start=None
def showsegs(segs):
    return ' '.join(g[1] if g[0]=='L' else '(%s)^%s'%(g[1],'inf' if g[2] is INF else g[2]) for g in segs)
ne=[0]; cur={}
def stop(sim,side):
    if side<0 and sim.segs[sim.si-1][2] is INF if sim.segs[sim.si-1][0]=='B' else False:
        if sim.st!=4: return False
        for g in sim.segs:
            if g[0]=='B' and g[2] is not INF and len(g[1])!=23:
                x=lin(g[2])
                if x.isconst() and 4<x.k<100: return False
        ne[0]+=1
        print('EDGE %d  %.0fs'%(ne[0],time.time()-t0)); sys.stdout.flush()
        if not sym: print('   ',sim.show(46))
        return True
    return False
vals=None
while ne[0]<=NE:
    try: r=s.run(maxsteps=10**9,stop=stop)
    except Halt: print('HALT'); break
    except Fail as e: print('FAIL',e); print(s.show(46)); break
    if r!='stop': print(r, s.infinite); break
    if sym:
        if s.wit is not None:
            print('RULE %d'%(ne[0]-1)); print('  FROM',showsegs(s.start)); print('  TO  ',showsegs(s.segs))
            print('  IF  ',' '.join('%s>=%d'%(v,x) for v,x in sorted(s.lb.items())),' '.join('%s<=%d'%(v,x) for v,x in sorted(s.ub.items())),' '.join('%r>=%d'%(c,m) for c,m in s.cons),'|',' ; '.join(x.strip() for x in s.sublog))
            print('  REAL',s.wit); sys.stdout.flush()
            conc(s); s.compress()
        symbolize(s)
    s.seen={}
    # step past the request
    s.unroll(-1); s.lastreq=None
