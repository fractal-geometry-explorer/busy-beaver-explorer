"""Complete search (SAT) for a finite automaton over the gaps 1 to 4 that proves non-halting for the four starts at once, with
the trip rules of lean/Trips.lean as steps and the block side kept exactly.  Needs python-sat.
  g++ -O2 -std=c++17 -shared -fPIC -o /tmp/oracle.so oracle.cpp; g++ -O2 -std=c++17 -o /tmp/pairs pairs.cpp
  /tmp/pairs 20 100 1000 10000000 600 > /tmp/pairs.txt; python3 search.py STATES SECONDS SEED PERMUTATIONS   (6 600 1 120)
"NONE" means that no automaton with that many states works; "timeout" decides nothing."""
import sys,ctypes,itertools,random,time
from pysat.solvers import Cadical153
n,lim,seed,PM=[int(x) for x in sys.argv[1:5]]
lib=ctypes.CDLL('/tmp/oracle.so');lib.setup(b'starts.txt');rnd=random.Random(seed)
A=ctypes.c_int*(4*n);v=lambda q,g,t:1+(q*4+g)*(n+1)+t
s=Cadical153()
for q in range(n):
  for g in range(4):
    s.add_clause([v(q,g,t) for t in range(n+1)])
    for a,b in itertools.combinations(range(n+1),2): s.add_clause([-v(q,g,a),-v(q,g,b)])
tr=[l.split() for l in open('/tmp/pairs.txt')][1:]; us=['' if u=='-' else u for u,_ in tr]; ix={u:i for i,u in enumerate(us)}
# close under prefixes
allu=set(us)
for u in us:
    for i in range(len(u)): allu.add(u[:i])
base=n*4*(n+1)+1; order=sorted(allu,key=lambda u:(len(u),u)); no={u:i for i,u in enumerate(order)}
x=lambda u,q:base+no[u]*n+q
s.add_clause([x('',0)])
for u in order:
    s.add_clause([x(u,q) for q in range(n)])
    for a,b in itertools.combinations(range(n),2): s.add_clause([-x(u,a),-x(u,b)])
    if u:
        g=int(u[-1])-1
        for q in range(n):
            s.add_clause([-x(u[:-1],q),-v(q,g,n)])
            for t in range(n): s.add_clause([-x(u[:-1],q),-v(q,g,t),x(u,t)])
npair=0
for i,(u,row) in enumerate(tr):
    for j in range(i):
        if row[j]=='x':
            npair+=1
            for q in range(n): s.add_clause([-x(us[i],q),-x(us[j],q)])
print('trie',len(order),'pairs',npair,flush=True)
perms=list(itertools.permutations(range(1,n))) if n<=7 else None
t0=time.time();it=0;hist={}
while time.time()-t0<lim:
    if not s.solve(): print('n',n,'NONE',it,'its',round(time.time()-t0,1));break
    m=set(x for x in s.get_model() if x>0);d=A()
    for q in range(n):
        for g in range(4):
            for t in range(n+1):
                if v(q,g,t) in m:d[q*4+g]=t if t<n else -1
    kept=[]
    for r in range(3):
        k=A()
        if not lib.check(n,d,rnd.randrange(10**9),k): print('FOUND',n,round(time.time()-t0,1),[list(d[q*4:q*4+4]) for q in range(n)],flush=True);sys.exit()
        c=[(i//4,i%4,d[i]) for i in range(4*n) if k[i]]
        if c not in kept: kept.append(c)
    it+=1
    for c in kept:
        hist[len(c)]=hist.get(len(c),0)+1
        P=perms if perms and len(perms)<=PM else [rnd.sample(range(1,n),n-1) for _ in range(PM)]
        seen=set()
        for p in P:
            f=lambda q:0 if q==0 else (n if q==-1 else p[q-1])
            cl=tuple(sorted(-v(f(q),g,f(t)) for q,g,t in c))
            if cl not in seen: seen.add(cl);s.add_clause(list(cl))
    if it%5000==0: print(it,round(time.time()-t0,1),sorted(hist.items()),flush=True)
else: print('n',n,'timeout',it,sorted(hist.items()))
