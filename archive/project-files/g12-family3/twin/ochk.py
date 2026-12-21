import sys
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
def check(D,Acc,goals):
  n=len(D)
  def dl(q,s):
    for c in s: q=D[q][int(c)]
    return q
  # dead: no Acc reachable
  reach=lambda q:{q}
  dead=set()
  for q in range(n):
    seen={q};st=[q]
    while st:
      x=st.pop()
      for c in (0,1):
        y=D[x][c]
        if y not in seen: seen.add(y);st.append(y)
    if not (seen & set(Acc)): dead.add(q)
  def inc(x,y):
    seen={(x,y)};st=[(x,y)]
    while st:
      a,b=st.pop()
      if a in Acc and b not in Acc: return False
      for c in (0,1):
        z=(D[a][c],D[b][c])
        if z not in seen: seen.add(z);st.append(z)
    return True
  # greatest fixpoint over Cl candidates: start with all pairs, remove failing
  Cl={(q,p) for q in range(n) for p in range(n)}
  def ok(q,p):
    if q in dead: return True
    for w in bad:
      if dl(q,w) not in dead: return ('bad',w)
    for w,(w2,k) in rules.items():
      a=dl(q,w);b=dl(p,w2)
      if a in dead: continue
      if k==0 and not inc(a,b): return ('inc',w)
      if k==1 and (a,b) not in Cl: return ('cl',w)
      if k==2 and not any((a,r) in Cl and (r,b) in Cl for r in range(n)): return ('cl2',w)
    return True
  ch=True
  while ch:
    ch=False
    for x in list(Cl):
      if ok(*x) is not True: Cl.discard(x);ch=True
  for g in goals: print(g, g in Cl, ok(*g))
  return Cl
D=[[1,7],[4,2],[10,3],[0,10],[6,5],[0,10],[0,10],[10,8],[9,10],[0,10],[10,10]]
Acc={0,1,3,4,5,6,9}
if __name__=='__main__': check(D,Acc,[(0,0)])
