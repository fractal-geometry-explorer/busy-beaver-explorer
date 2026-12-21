import sys, itertools; sys.path.insert(0,'/home/user/w')
from gen import *
def derive(ctx, lead, off, L=7, m=3):
  A='.Xab'
  cache={}
  def out(t):
    if t not in cache:
      r=ctx.g(lead+''.join(R[c] for c in t+'....'))
      if len(r)>1: cache[t]=r[0]+str(r[1:])
      else:
        o=r[0]; assert o[:off]==lead, (o[:off],lead)
        cache[t]=sym(o,off).split('|')[1]
    return cache[t]
  def residual(p):
    outs={s:out(p+s) for s in map(''.join,itertools.product(A,repeat=m))}
    vals=list(outs.values()); cp=vals[0]
    for v in vals:
      i=0
      while i<len(cp) and i<len(v) and cp[i]==v[i]: i+=1
      cp=cp[:i]
    cp=cp[:len(p)]
    return cp, tuple(sorted((s,v[len(cp):]) for s,v in outs.items()))
  names={}; reps={}
  for Lp in range(0,L-m+1):
    for p in map(''.join,itertools.product(A,repeat=Lp)):
      cp,res=residual(p)
      if res not in names: names[res]='S%d'%len(names); reps[names[res]]=p
  for nm,p in reps.items():
    if len(p)+1+m>L+1: continue
    cp,_=residual(p); row=[]
    for x in A:
      cp2,res2=residual(p+x); row.append(f"{x}->{names.get(res2,'?')}:'{cp2[len(cp):]}'")
    print(nm,repr(p),' | '.join(row))
  bad=[k for k,v in cache.items() if '(' in v or '?' in v]
  print('nonclosed/halts:',len(bad),bad[:5])
if __name__=="__main__":
  derive(Ctx(sys.argv[1],int(sys.argv[2])), sys.argv[3], len(sys.argv[3]))
