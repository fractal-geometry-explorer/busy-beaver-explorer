import sys, itertools, functools, collections
from g import *
D=int(sys.argv[1]); L=int(sys.argv[2]); SUFS=[parse(s) for s in sys.argv[3].split(',')]
@functools.lru_cache(maxsize=None)
def doom(t,k):
    U=M.G(t)
    if U=='HALT': return 0
    if isinstance(U,str): return None
    if k==0: return -1
    for y in (0,1):
        n=split(U,y)
        if len(n)>20: continue
        d=doom(n,k-1)
        if d is not None and d>=0: return d+1
    return -1
def gram(t):
    for i,(a,b) in enumerate(zip(t,t[1:])):
        if a==(3,0) and not (b[0]%2==0 and b[1]==3): return False
        if a==(3,2) and not (b[0]%2==1 and b[1]==3): return False
        if b==(3,2) and a!=(1,3): return False
    # slots: a T or S in a second slot must have partner 1: check for both global parities -> require for parity 0 only? skip
    ev=lambda x:x[1]==3 and x[0]%2==0
    for a,b,c in zip(t,t[1:],t[2:]):
        if ev(a) and ev(b) and ev(c): return False
    return True
body=[(1,3),(3,3),(5,3),(7,3),(9,3),(2,3),(4,3),(6,3),(8,3),(3,0),(3,2)]
res=collections.defaultdict(list); tot=0
for SUF in SUFS:
 for n in range(L+1):
  for w in itertools.product(body,repeat=n):
    t=tuple(w)+SUF
    if not gram(t): continue
    tot+=1
    for lead in [(),((1,3),)]:
      d=doom(lead+t,D)
      if d is not None and d>=0: res[n].append((fmt(lead+t),d))
import pickle; pickle.dump(dict(res),open(sys.argv[4],"wb"))
print("total",tot)
for n in sorted(res):
    print(n,len(res[n]))
    for x in res[n][:30]: print('   ',x)
