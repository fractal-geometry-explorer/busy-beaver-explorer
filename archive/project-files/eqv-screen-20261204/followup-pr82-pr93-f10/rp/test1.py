import sys,random
sys.path.insert(0,'.')
from walker import *
def direct(M,n):
    T=parse_tm(M); t={};h=0;q=0
    for i in range(n):
        r=T[(q,t.get(h,0))]
        if r is None: return ('H',i,q)
        t[h]=r[0];h+=r[1];q=r[2]
    return t,h,q
for M in sys.argv[1:]:
    w=Walker(M,[],0,[],0)
    # run walker for exactly N real steps is hard with accel; instead compare halting/steps on halting machines
    r=w.run(maxiter=2*10**6)
    print(M,r,w.steps,w.naccel,w.nstep)
