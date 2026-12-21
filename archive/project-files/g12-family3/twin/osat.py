"""Visit-level closed language, DFA read outward from the head (near cell first).
L_q = { u 0^inf : delta*(q,u) in Acc }, Acc closed under 0.  Cl(q,p): for S in L_q the visit from B on S
never uses a bad window and returns V(S) in L_p.  Top(q): top tapes lie in L_q; the next is 0 V(S)."""
import sys,json,time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
_a=sys.argv; sys.argv=['x']; exec(open('win.py').read().split("L=int")[0]); sys.argv=_a
GOOD={'01','000','0010','00110','0011100','1100','11011000110'}
Lmax=12;leaves={}
def explore(w):
  r=run(w)
  if r[0] in ('need','readV') and len(w)<Lmax:
    for b in (0,1): explore(w+[b])
  else: leaves[''.join(map(str,w))]=r
explore([])
rules={w:(r[2],r[3]) for w,r in leaves.items() if w in GOOD}
bad=[w for w in leaves if w not in GOOD]
def solve(n,extra=None):
  pool=IDPool();cl=[]
  d=lambda i,c,j: pool.id(('d',i,c,j))
  Acc=lambda q: pool.id(('A',q)); Dead=lambda q: pool.id(('D',q))
  Cl=lambda q,p: pool.id(('C',q,p)); Inc=lambda x,y: pool.id(('I',x,y)); Top=lambda q: pool.id(('T',q))
  for i in range(n):
    for c in (0,1):
      cl.append([d(i,c,j) for j in range(n)])
      for j in range(n):
        for k in range(j+1,n): cl.append([-d(i,c,j),-d(i,c,k)])
  for i in range(n):
    for j in range(n):
      cl.append([-Acc(i),-d(i,0,j),Acc(j)])
      for c in (0,1): cl.append([-Dead(i),-d(i,c,j),Dead(j)])
    cl.append([-Dead(i),-Acc(i)])
    for j in range(n):
      cl.append([-Inc(i,j),-Acc(i),Acc(j)])
      for c in (0,1):
        for x in range(n):
          for y in range(n): cl.append([-Inc(i,j),-d(i,c,x),-d(j,c,y),Inc(x,y)])
  memo={}
  def P(q,s):  # dict state->var "delta*(q,s)=state"
    if (q,s) in memo: return memo[(q,s)]
    if s=='': v={a:(True if a==q else False) for a in range(n)}
    else:
      prev=P(q,s[:-1]);c=int(s[-1]);v={}
      for a in range(n):
        x=pool.id(('P',q,s,a));v[a]=x
        for m in range(n):
          if prev[m] is False: continue
          cl.append(([] if prev[m] is True else [-prev[m]])+[-d(m,c,a),x])
      # also at most one (functional): x(a) -> exists m prev & d
    memo[(q,s)]=v;return v
  def lit(v):  # literal meaning NOT v (for clause), None if v True, skip if False
    return v
  for q in range(n):
    for p in range(n):
      g=[-Cl(q,p)]
      for w in bad:
        for a,x in P(q,w).items():
          if x is False: continue
          cl.append(g+([] if x is True else [-x])+[Dead(a)])
      for w,(w2,k) in rules.items():
        for a,x in P(q,w).items():
          if x is False: continue
          ga=g+([] if x is True else [-x])
          for b,y in P(p,w2).items():
            if y is False: continue
            gb=ga+([] if y is True else [-y])
            if k==0: cl.append(gb+[Inc(a,b)])
            elif k==1: cl.append(gb+[Cl(a,b)])
            else:
              assert k==2
              ch=[pool.id(('K',q,p,w,a,b,r)) for r in range(n)]
              cl.append(gb+ch)
              for r in range(n):
                cl.append([-ch[r],Cl(a,r)]);cl.append([-ch[r],Cl(r,b)])
  # top
  cl.append([Top(0)])
  for a,x in P(0,'11').items():
    if x is not False: cl.append(([] if x is True else [-x])+[Acc(a)])
  for q in range(n):
    sel=[pool.id(('S',q,t,b)) for t in range(n) for b in range(n)]
    cl.append([-Top(q)]+sel)
    for t in range(n):
      for b in range(n):
        s=pool.id(('S',q,t,b));cl.append([-s,Top(t)]);cl.append([-s,d(t,0,b)]);cl.append([-s,Cl(q,b)])
  # symmetry: none
  S=Cadical153(bootstrap_with=cl)
  if not S.solve(): return None
  M=set(x for x in S.get_model() if x>0)
  D=[[[j for j in range(n) if d(i,c,j) in M][0] for c in (0,1)] for i in range(n)]
  acc=[i for i in range(n) if Acc(i) in M];top=[i for i in range(n) if Top(i) in M]
  C=[(q,p) for q in range(n) for p in range(n) if Cl(q,p) in M]
  return dict(D=D,acc=acc,top=top,C=C)
if __name__=='__main__':
  print(len(bad),'bad',sorted(rules),flush=True)
  for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    t=time.time();r=solve(n);print(n,'SAT' if r else 'UNSAT',round(time.time()-t,1),json.dumps(r) if r else '',flush=True)
    if r: break
