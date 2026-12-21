"""Tiny regex -> NFA -> DFA over {0,1}; build languages for the visit-level check."""
import itertools
class N:
  def __init__(s): s.n=0; s.eps={}; s.tr={}
  def new(s): s.n+=1; return s.n-1
def lit(nf,w):
  a=nf.new();x=a
  for c in w:
    y=nf.new();nf.tr.setdefault((x,int(c)),set()).add(y);x=y
  return a,x
def alt(nf,parts):
  a=nf.new();b=nf.new()
  for (x,y) in parts: nf.eps.setdefault(a,set()).add(x);nf.eps.setdefault(y,set()).add(b)
  return a,b
def cat(nf,parts):
  for (x,y),(u,v) in zip(parts,parts[1:]): nf.eps.setdefault(y,set()).add(u)
  return parts[0][0],parts[-1][1]
def star(nf,p):
  a=nf.new();x,y=p;nf.eps.setdefault(a,set()).add(x);nf.eps.setdefault(y,set()).add(a);return a,a
def opt(nf,p):
  a,b=p;nf.eps.setdefault(a,set()).add(b);return p
def words(nf,ws): return alt(nf,[lit(nf,w) for w in ws])
def closure(nf,S):
  S=set(S);st=list(S)
  while st:
    x=st.pop()
    for y in nf.eps.get(x,()):
      if y not in S: S.add(y);st.append(y)
  return frozenset(S)
def dfa(nf,start,final):
  s0=closure(nf,{start});idx={s0:0};Q=[s0];D=[]
  i=0
  while i<len(Q):
    S=Q[i];row=[]
    for c in (0,1):
      T=closure(nf,{y for x in S for y in nf.tr.get((x,c),())})
      if T not in idx: idx[T]=len(Q);Q.append(T)
      row.append(idx[T])
    D.append(row);i+=1
  F={i for i,S in enumerate(Q) if final in S}
  # Acc: can reach F reading 0s
  Acc=set()
  for i in range(len(Q)):
    x=i;seen=set()
    while x not in seen:
      if x in F: Acc.add(i);break
      seen.add(x);x=D[x][0]
  return minimize(D,Acc)
def minimize(D,Acc):
  n=len(D);part={i:(i in Acc) for i in range(n)}
  while True:
    sig={i:(part[i],part[D[i][0]],part[D[i][1]]) for i in range(n)}
    ids={};new={}
    for i in range(n): new[i]=ids.setdefault(sig[i],len(ids))
    if len(set(new.values()))==len(set(part.values())): part=new;break
    part=new
  m=len(set(part.values()));order={};
  # renumber so that state of 0 is 0
  q=[part[0]];order[part[0]]=0
  D2=[None]*m
  i=0
  while i<len(q):
    p=q[i];rep=[x for x in range(n) if part[x]==p][0]
    row=[]
    for c in (0,1):
      t=part[D[rep][c]]
      if t not in order: order[t]=len(q);q.append(t)
      row.append(order[t])
    D2[order[p]]=row;i+=1
  Acc2={order[part[x]] for x in Acc}
  return D2,Acc2
