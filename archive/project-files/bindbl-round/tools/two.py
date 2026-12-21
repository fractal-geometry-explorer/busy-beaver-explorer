# calls of two types: enter X in state A or C; both return in C? test words
import itertools
from round import T
def visit(w,q,ret,depth=0):
  """call of type q on w+X: returns (w', list of call types passed) or None. ret: dict type->return state"""
  c=list(map(int,w)); h=0; s=q; calls=[]; n=len(c)
  for _ in range(5000):
    if h==n:
      if s not in ret: return ('bad',s)
      calls.append(s); h=n-1; s=ret[s]; continue
    if h<0:
      return (''.join(map(str,c)),tuple(calls),s)
    tr=T[(s,c[h])]
    if tr is None: return ('halt',)
    c[h]=tr[0]; h+=tr[1]; s=tr[2]
  return None
if __name__=="__main__":
  for retC in 'ABCDEF':
   ret={'A':'C','C':retC}
   ok=0;res=[]
   for w in ['000','010','1110','01110']:
     for q in 'AC':
       r=visit(w,q,ret); res.append((w,q,r))
   print(retC,res)
