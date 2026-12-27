# visit_rules.py TAPEFILE NVISITS [SYMMIN]: like epi_rules.py but cuts at every edge visit (head leaves the left
# end in state E) and makes every block count >= SYMMIN an unknown. The untouched right part of the tape (identical
# tokens in FROM and TO) is dropped, and identical rules are counted.
import sys,time,os
from symload import *
from prefix_rule import showsegs
from collections import Counter
M=os.environ.get('M','1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA')
t,p,st=open(sys.argv[1]).read().split()
NV=int(sys.argv[2]); SYMMIN=int(sys.argv[3]) if len(sys.argv)>3 else 1
s=load(M,t,int(p),st); t0=time.time()
def isvisit(sim,side):
    return side<0 and sim.st==4 and sim.segs[sim.si-1][0]=='B' and sim.segs[sim.si-1][2] is INF
def symbolize(sim):
    lb={};wit={};i=0
    for g in sim.segs:
        if g[0]=='B' and g[2] is not INF:
            x=lin(g[2]).k
            if x>=SYMMIN: v='k' if len(g[1])==23 else 'n%d'%i; i+=(v!='k'); g[2]=Lin(0,{v:1}); lb[v]=0; wit[v]=x
    sim.lb=lb; sim.wit=wit; sim.ub={}; sim.cons=[]; sim.sublog=[]; sim.start=[list(g) for g in sim.segs]
def conc(sim):
    env={v:Lin(x) for v,x in sim.wit.items()}
    for g in sim.segs:
        if g[0]=='B' and g[2] is not INF: g[2]=lin(g[2]).subst(env)
    sim.wit=None; sim.lb={}; sim.ub={}; sim.cons=[]; sim.start=None
cnt=Counter(); order=[]; seq=[]
s.run(maxsteps=10**7,stop=isvisit)
SKIP=int(os.environ.get('SKIP','0'))
for _ in range(SKIP):
    s.seen={}; s.unroll(-1); s.lastreq=None; s.run(maxsteps=10**8,stop=isvisit)
for v in range(NV):
    symbolize(s); s.seen={}; s.unroll(-1); s.lastreq=None
    try: r=s.run(maxsteps=10**8,stop=isvisit)
    except (Fail,Halt) as ex: print('STOP',type(ex).__name__,ex); break
    if r!='stop': print(r,s.infinite); break
    a=showsegs(s.start[1:]).split(); b=showsegs(s.segs[1:]).split()
    used=set()
    for c,m in s.cons: used|=set(c.c)
    used|={v for v,x in s.lb.items() if x>0}|set(s.ub)
    import re
    while a and b and a[-1]==b[-1] and not (set(re.findall(r"[a-z]\w*'*",a[-1].split('^')[-1])) & used if a[-1].startswith('(') else False): a.pop(); b.pop()
    cond=' '.join('%s>=%d'%(v,x) for v,x in sorted(s.lb.items()) if x)+' '+' '.join('%s<=%d'%(v,x) for v,x in sorted(s.ub.items()))+' '+' '.join('%r>=%d'%(c,m) for c,m in s.cons)+' | '+' ; '.join(x.split('  ')[0] for x in s.sublog)
    key=(' '.join(a),' '.join(b),cond)
    if key not in cnt: order.append(key)
    cnt[key]+=1; seq.append(order.index(key))
    conc(s); s.compress()
print('%d visits, %d distinct rules, %.0fs'%(len(seq),len(order),time.time()-t0))
print('sequence:',' '.join(map(str,seq)))
for i,k in enumerate(order):
    print('R%d x%d\n  FROM %s\n  TO   %s\n  IF   %s'%(i,cnt[k],k[0],k[1],k[2]))
