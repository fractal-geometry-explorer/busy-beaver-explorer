import itertools
from tm10 import *
from cmpO import Oz,Oout
def wall_rule(os,V,rest,a,b):
    o2=list(os)+[(0,V-1)]
    seg=Oout(o2,a)
    assert seg[-1]==(0,0,1), seg
    seg=seg[:-1]
    if rest:
        k,u,v=rest[0]; rest=[(k,u,v+1)]+rest[1:]
    return seg+rest, b+3, 1
bad=[];good=0
R=range(0,3)
for n in (0,1,2):
  for os in itertools.product([(x,y) for x in range(1,4) for y in R],repeat=n):
    for V in (1,2,3):
      for rest in ([],[(1,2,2)],[(0,2,2)],[(0,0,1)],[(1,3,1),(0,2,2)]):
        for a in (1,2,3):
          ds=[(1,x+1,y+1) for x,y in os]+[(1,1,V)]+rest; b=3
          r=run_to_K(Kstr(ds,a,b))
          exp=wall_rule(os,V,rest,a,b)
          if r[0]!=Kstr(*exp): bad.append((os,V,rest,a,r[0],Kstr(*exp)))
          else: good+=1
print('wall fail',len(bad),'good',good)
for x in bad[:8]: print(x)
from collections import Counter
print(Counter((x[1],len(x[0])) for x in bad))
for x in bad:
    if x[1]>=2: print(x); break
for x in bad:
    if x[1]>=2 and x[2]: print(x[:4]); print(' act',x[4]); print(' exp',x[5]); break
for x in bad:
    if x[1]>=2 and x[2] and x[0]: print(x[:4]); print(' act',x[4]); print(' exp',x[5]); break
