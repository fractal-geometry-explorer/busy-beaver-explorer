import functools,pickle,sys
from tree import table,build
def rdiag(T,D,Acc,Cl,q,p,MC=14,depth=0,maxd=6,seen=None):
  seen=seen if seen is not None else set()
  if (q,p) in seen or depth>maxd: return
  seen.add((q,p))
  tr=table(T);nodes,root=build(tr,MC);n=len(D)
  def dl(x,s):
    for c in s: x=D[x][c]
    return x
  dead=rdiag.dead
  def inc(x,y):
    sn={(x,y)};st=[(x,y)]
    while st:
      a,b=st.pop()
      if a in Acc and b not in Acc: return False
      for c in (0,1):
        z=(D[a][c],D[b][c])
        if z not in sn: sn.add(z);st.append(z)
    return True
  fails=[]
  def go(k,x,path,hyp):
    if x in dead: return True
    nd=nodes[k]
    if nd[0]=='read':
      rs=[go(nd[1+c],D[x][c],path+str(c),hyp) for c in (0,1)]
      return all(rs)
    if nd[0]=='call':
      ys=[y for y in range(n) if (x,y) in Cl or (x,y)==hyp]
      if any(go(nd[1],y,path+'V',hyp) for y in ys): return True
      # which y would work if Cl(x,y)?
      if hyp is None:
        cand=[y for y in range(n) if y not in dead and go(nd[1],y,path+'V',(x,y))]
        fails.append(('call',path,x,cand[:5]))
      return False
    if nd[0]=='bad': fails.append(('bad',nd[1],path,x)); return False
    if not inc(x,dl(p,nd[1])): fails.append(('exit',path,''.join(map(str,nd[1])),x)); return False
    return True
  go(root,q,'',None)
  print('  '*depth+f'Cl({q},{p}) fails:',[f for f in fails if f[0]=='call'][:6])
  for f in fails[:2]:
    if f[0]=='call' and f[3]: rdiag(T,D,Acc,Cl,f[2],f[3][0],MC,depth+1,maxd,seen)
if __name__=='__main__':
  D,A,Cl,shapes=pickle.load(open('b6.pkl','rb'))
  n=len(D);dead=set()
  for x in range(n):
    sn={x};st=[x]
    while st:
      y=st.pop()
      for c in (0,1):
        if D[y][c] not in sn: sn.add(D[y][c]);st.append(D[y][c])
    if not sn&A: dead.add(x)
  rdiag.dead=dead
  import sys; q,p=map(int,sys.argv[1:3]); rdiag("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE",D,A,Cl,q,p,maxd=int(sys.argv[3]))
