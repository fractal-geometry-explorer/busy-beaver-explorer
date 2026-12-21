"""Visit-level closed language with the visit tree (tree.py).  DFA read outward from the head.
Cl(q,p): every visit of a tape in L_q stays inside the tree's good leaves and ends with a tape in L_p."""
import sys,json,time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from tree import table,build
def solve(T,n,MC,timeout=None):
  tr=table(T);nodes,root=build(tr,MC)
  pool=IDPool();cl=[]
  d=lambda i,c,j: pool.id(('d',i,c,j))
  Acc=lambda q: pool.id(('A',q)); Dead=lambda q: pool.id(('D',q))
  Cl=lambda q,p: pool.id(('C',q,p)); Inc=lambda x,y: pool.id(('I',x,y)); Top=lambda q: pool.id(('T',q))
  R=lambda q: pool.id(('R',q))
  X=lambda q,k,x: pool.id(('X',q,k,x))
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
  # dead must be truly dead: not needed for soundness (Dead only weakens obligations if wrong?)  Dead(x) claims L_x empty:
  # enforced by: Dead -> not Acc and successors Dead, so every path from x avoids Acc: L_x empty. ok.
  memo={}
  def P(q,s):
    if (q,s) in memo: return memo[(q,s)]
    if len(s)==0: v={a:(a==q) for a in range(n)}
    else:
      prev=P(q,s[:-1]);c=s[-1];v={}
      for a in range(n):
        x=pool.id(('P',q,s,a));v[a]=x
        for m in range(n):
          if prev[m] is False: continue
          cl.append(([] if prev[m] is True else [-prev[m]])+[-d(m,c,a),x])
    memo[(q,s)]=v;return v
  for q in range(n):
    for p in range(n): cl.append([-Cl(q,p),R(q)])
    cl.append([-R(q),X(q,root,q)])
    for k,nd in enumerate(nodes):
      for x in range(n):
        g=[-X(q,k,x)]
        if nd[0]=='read':
          for c in (0,1):
            for y in range(n): cl.append(g+[-d(x,c,y),X(q,nd[1+c],y)])
        elif nd[0]=='call':
          sel=[pool.id(('S',q,k,x,y)) for y in range(n)]
          cl.append(g+[Dead(x)]+sel)
          for y in range(n):
            s=pool.id(('S',q,k,x,y));cl.append([-s,Cl(x,y)]);cl.append([-s,X(q,nd[1],y)])
        elif nd[0]=='bad':
          cl.append(g+[Dead(x)])
        else:
          cells=nd[1]
          for p in range(n):
            for b,y in P(p,cells).items():
              if y is False: continue
              cl.append(g+[-Cl(q,p)]+([] if y is True else [-y])+[Dead(x),Inc(x,b)])
  cl.append([Top(0)])
  for a,x in P(0,(1,1)).items():
    if x is not False: cl.append(([] if x is True else [-x])+[Acc(a)])
  for q in range(n):
    sel=[pool.id(('TS',q,t,b)) for t in range(n) for b in range(n)]
    cl.append([-Top(q)]+sel)
    for t in range(n):
      for b in range(n):
        s=pool.id(('TS',q,t,b));cl.append([-s,Top(t)]);cl.append([-s,d(t,0,b)]);cl.append([-s,Cl(q,b)])
  S=Cadical153(bootstrap_with=cl)
  if not S.solve(): return None
  M=set(x for x in S.get_model() if x>0)
  D=[[[j for j in range(n) if d(i,c,j) in M][0] for c in (0,1)] for i in range(n)]
  return dict(D=D,acc=[i for i in range(n) if Acc(i) in M],dead=[i for i in range(n) if Dead(i) in M],
              top=[i for i in range(n) if Top(i) in M],C=[(q,p) for q in range(n) for p in range(n) if Cl(q,p) in M])
if __name__=='__main__':
  T=sys.argv[1];MC=int(sys.argv[2])
  for n in range(int(sys.argv[3]),int(sys.argv[4])+1):
    t=time.time();r=solve(T,n,MC);print(n,'SAT' if r else 'UNSAT',round(time.time()-t,1),json.dumps(r) if r else '',flush=True)
    if r: break
