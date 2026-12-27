# onerule.py "FROM tokens" [witness value]: runs one edge visit from the given tape with all counts unknown
import sys,re,os,time
from prefix_rule import *
from rsum import comp
def isvisit(sim,side):
    return side<0 and sim.st==4 and sim.segs[sim.si-1][0]=='B' and sim.segs[sim.si-1][2] is INF
frm=psegs('(0)^inf '+sys.argv[1]); W=int(sys.argv[2]) if len(sys.argv)>2 else 1000
wit={};i=0
for g in frm:
    if g[0]=='B' and g[2] is not INF:
        e=lin(g[2])
        if e.isconst(): v='k' if len(g[1])==23 else 'm%d'%i; i+=1; wit[v]=e.k; g[2]=Lin(0,{v:1})
        else:
            for v in e.c: wit[v]=10 if v=='k' else W
s=Sim(T,[list(g) for g in frm],1,-1,4); s.wit=dict(wit); s.lb={v:0 for v in wit}; s.start=[list(g) for g in s.segs]
t0=time.time(); s.unroll(-1); r=s.run(maxsteps=10**8,stop=isvisit)
print(r,'%.0fs'%(time.time()-t0)); print('FROM',comp(showsegs(s.start[1:]))[:300]); print('TO  ',comp(showsegs(s.segs[1:]))[:300])
print('IF  ',' '.join('%s>=%d'%(v,x) for v,x in sorted(s.lb.items()) if x),' '.join('%s<=%d'%(v,x) for v,x in sorted(s.ub.items())),' '.join('%r>=%d'%(c,m) for c,m in s.cons)[:300],'|',' ; '.join(x.split('  ')[0] for x in s.sublog)[:300])
