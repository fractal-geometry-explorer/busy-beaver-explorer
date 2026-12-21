"""Check a fixed DFA (outward) for closure under the visit tree plus the top loop."""
import sys,functools
from tree import table,build
def check(T,D,Acc,MC=14,verbose=True):
  tr=table(T);nodes,root=build(tr,MC);n=len(D)
  def dl(q,s):
    for c in s: q=D[q][c]
    return q
  dead=set()
  for q in range(n):
    seen={q};st=[q]
    while st:
      x=st.pop()
      for c in (0,1):
        if D[x][c] not in seen: seen.add(D[x][c]);st.append(D[x][c])
    if not seen&Acc: dead.add(q)
  @functools.lru_cache(None)
  def inc(x,y):
    seen={(x,y)};st=[(x,y)]
    while st:
      a,b=st.pop()
      if a in Acc and b not in Acc: return False
      for c in (0,1):
        z=(D[a][c],D[b][c])
        if z not in seen: seen.add(z);st.append(z)
    return True
  Cl={(q,p) for q in range(n) for p in range(n) if q not in dead}
  def ok(q,p):
    memo={}
    def go(k,x):
      if x in dead: return True
      key=(k,x)
      if key in memo: return memo[key]
      nd=nodes[k]
      if nd[0]=='read': r=all(go(nd[1+c],D[x][c]) for c in (0,1))
      elif nd[0]=='call': r=any((x,y) in Cl and go(nd[1],y) for y in range(n))
      elif nd[0]=='bad': r=False
      else: r=inc(x,dl(p,nd[1]))
      memo[key]=r;return r
    return go(root,q)
  ch=True;rnd=0;first=[]
  while ch:
    ch=False;rem=[]
    for x in sorted(Cl):
      if not ok(*x): rem.append(x)
    for x in rem: Cl.discard(x);ch=True
    if rnd==0: first=rem
    rnd+=1
  check.first=first
  # top: greatest set Top containing 0 with Top(q) -> exists t in Top, Cl(q, D[t][0])
  Top=set(range(n))-dead
  ch=True
  while ch:
    ch=False
    for q in list(Top):
      if not any((q,D[t][0]) in Cl for t in Top): Top.discard(q);ch=True
  s0=dl(0,(1,1))
  res=0 in Top and s0 in Acc
  if verbose: print('states',n,'dead',len(dead),'Cl',len(Cl),'Top',sorted(Top),'closed' if res else 'NOT closed')
  return res,Cl,Top
if __name__=='__main__':
  from build2 import build as b2
  D,A=b2(True);check("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE",D,A)
  from build1 import build as b1
  D,A=b1(True);check("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE",D,A)
