import sys, itertools, functools, collections
from g import *
D=int(sys.argv[1]); L=int(sys.argv[2]); SUFS=[parse(s) for s in sys.argv[3].split(",")]
@functools.lru_cache(maxsize=None)
def doom(t,k):
    U=M.G(t)
    if U=='HALT': return 0
    if isinstance(U,str): return None
    if k==0: return -1
    for y in (0,1):
        n=split(U,y)
        if len(n)>18: continue
        d=doom(n,k-1)
        if d is not None and d>=0: return d+1
    return -1
body=[(1,3),(3,3),(5,3),(7,3),(2,3),(4,3),(6,3),(8,3),(3,0),(3,2)]
res=collections.defaultdict(list); tot=0
for SUF in SUFS:
 for n in range(L+1):
  for w in itertools.product(body,repeat=n):
   for lead in [(),((1,3),)]:
    t=lead+tuple(w)+SUF; tot+=1
    d=doom(t,D)
    if d is not None and d>=0: res[n].append((fmt(t),d))
import pickle; pickle.dump(dict(res),open(sys.argv[4],"wb"))
print("total",tot)
for n in sorted(res):
    print(n,len(res[n]))
    for x in res[n][:25]: print('   ',x)
