import sys,functools
from tree import table,build
from tchk import check
def diag(T,D,Acc,q,p,MC=14):
  res,Cl,Top=check(T,D,Acc,MC,verbose=False)
  tr=table(T);nodes,root=build(tr,MC);n=len(D)
  dead=set()
  for x in range(n):
    seen={x};st=[x]
    while st:
      y=st.pop()
      for c in (0,1):
        if D[y][c] not in seen: seen.add(D[y][c]);st.append(D[y][c])
    if not seen&Acc: dead.add(x)
  def dl(x,s):
    for c in s: x=D[x][c]
    return x
  def inc(x,y):
    seen={(x,y)};st=[(x,y)]
    while st:
      a,b=st.pop()
      if a in Acc and b not in Acc: return False
      for c in (0,1):
        z=(D[a][c],D[b][c])
        if z not in seen: seen.add(z);st.append(z)
    return True
  # find a failing path: print sequence of events
  def go(k,x,path):
    if x in dead: return True
    nd=nodes[k]
    if nd[0]=='read':
      for c in (0,1):
        if not go(nd[1+c],D[x][c],path+[str(c)]): return False
      return True
    if nd[0]=='call':
      ys=[y for y in range(n) if (x,y) in Cl]
      for y in ys:
        if go(nd[1],y,path+['V']): return True
      print('FAIL call at',''.join(path),'state',x,'Cl targets',ys); return False
    if nd[0]=='bad': print('FAIL bad',nd[1],''.join(path),'state',x); return False
    r=inc(x,dl(p,nd[1]))
    if not r: print('FAIL exit',''.join(path),'out',''.join(map(str,nd[1])),'x',x)
    return r
  go(root,q,[])
