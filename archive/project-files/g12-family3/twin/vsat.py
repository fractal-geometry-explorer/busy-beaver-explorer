"""Visit-level closed language for 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE.
DFA (n states) reads a half tape from the far end toward the head; state 0 loops on 0 (blank).
Reach(a): a visit of B can start on a half tape in state a.  F(a,c): the visit result can be in state c.
Windows: leaves of the prefix tree from win.py; only the seven good rules are allowed."""
import sys,json,time
sys.argv=[sys.argv[0]]+sys.argv[1:]
from pysat.solvers import Cadical153
from pysat.formula import IDPool
_a=sys.argv; sys.argv=['x']; exec(open('win.py').read().split("L=int")[0]); sys.argv=_a
GOOD={'01','10_','000','0010','00110','0011100','1100','11011000110'}
GOOD.discard('10_')
Lmax=12
leaves={}
def explore(w):
  r=run(w)
  if r[0] in ('need','readV') and len(w)<Lmax:
    for b in (0,1): explore(w+[b])
  else: leaves[''.join(map(str,w))]=r
explore([])
rules={};bad=[]
for w,r in leaves.items():
  if w in GOOD: assert r[0]=='exit' and r[1]=='C'; rules[w]=(r[2],r[3])
  else: bad.append(w)
def solve(n):
  pool=IDPool();cl=[]
  d=lambda i,c,j: pool.id(('d',i,c,j))
  R=lambda a: pool.id(('R',a)); F=lambda a,c: pool.id(('F',a,c)); Tp=lambda a: pool.id(('T',a))
  for i in range(n):
    for c in (0,1):
      cl.append([d(i,c,j) for j in range(n)])
      for j in range(n):
        for k in range(j+1,n): cl.append([-d(i,c,j),-d(i,c,k)])
  cl.append([d(0,0,0)])
  # path(b, string s read in order, a): variables P(b,s,a) built by prefix: reading rev(w) from b
  memo={}
  def path(b,s):
    # returns function a-> var meaning "delta*(b,s)=a"
    key=(b,s)
    if key in memo: return memo[key]
    if s=='':
      v={a:None for a in range(n)}; memo[key]=v; return v
    prev=path(b,s[:-1]); c=int(s[-1]); v={}
    for a in range(n):
      x=pool.id(('P',b,s,a)); v[a]=x
      for m in range(n):
        lits=[] if prev[m] is None and m==b else None
        if s[:-1]=='' and m!=b: continue
        pre=[] if s[:-1]=='' else [-prev[m]]
        cl.append(pre+[-d(m,c,a),x])
    memo[key]=v; return v
  def at(b,s,a):  # literal list meaning "not path" for clause building
    if s=='': return None if a==b else False
    return path(b,s)[a]
  for w in bad:
    s=w[::-1]
    for b in range(n):
      for a in range(n):
        x=at(b,s,a)
        if x is False: continue
        cl.append([-R(a)]+([] if x is None else [-x]))
  for w,(w2,k) in rules.items():
    s=w[::-1]; s2=w2[::-1]
    for b in range(n):
      for a in range(n):
        x=at(b,s,a)
        if x is False: continue
        pre=[-R(a)]+([] if x is None else [-x])
        cl.append(pre+[R(b)])
        # chain of k calls: states c_j; aux C(a,b,w,j,c)
        Cv=lambda j,c: pool.id(('C',w,a,b,j,c))
        cl.append(pre+[Cv(0,b)])
        for j in range(k):
          for c in range(n):
            cl.append([-Cv(j,c),R(c)])
            for e in range(n): cl.append([-Cv(j,c),-F(c,e),Cv(j+1,e)])
        for c in range(n):
          for e in range(n):
            y=at(c,s2,e)
            if y is False: continue
            cl.append([-Cv(k,c)]+([] if y is None else [-y])+[F(a,e)])
  # top: start S = 11 then blank: state delta(delta(0,1),1)
  for a in range(n):
    y=at(0,'11',a); cl.append([-y,Tp(a)])
    cl.append([-Tp(a),R(a)])
    for c in range(n):
      for e in range(n): cl.append([-Tp(a),-F(a,c),-d(c,0,e),Tp(e)])
  S=Cadical153(bootstrap_with=cl)
  if not S.solve(): return None
  M=set(x for x in S.get_model() if x>0)
  D=[[[j for j in range(n) if d(i,c,j) in M][0] for c in (0,1)] for i in range(n)]
  return D
if __name__=='__main__':
  print(len(leaves),'leaves',len(bad),'bad',sorted(rules))
  for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    t=time.time();D=solve(n);print(n,'SAT' if D else 'UNSAT',round(time.time()-t,1),json.dumps(D) if D else '',flush=True)
    if D: break
