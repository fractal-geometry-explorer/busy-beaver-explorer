import itertools,sys
from tm10 import *
# M_spec: K(map1 os ++ d0 u (S v) :: rest) a b -> K(map0 os ++ d1 (S u) v :: rest) (a+1) (b+2)
bad=[]
R=range(0,4)
for n in (0,1,2):
  for os in itertools.product([(x,y) for x in R for y in R],repeat=n):
    for u in R:
      for v in R:
        ds=[(1,x+1,y+1) for x,y in os]+[(0,u,v+1),(1,2,3)]
        out=[(0,x+1,y) for x,y in os]+[(1,u+1,v),(1,2,3)]
        a,b=3,3
        r=run_to_K(Kstr(ds,a,b))
        if r[0]!=Kstr(out,a+1,b+2): bad.append((os,u,v))
print('M_spec failures',len(bad))
from collections import Counter
print(Counter(tuple(sorted(set((x==0,y==0) for x,y in os))) for os,u,v in bad).most_common())
print(Counter((u,v) for os,u,v in bad if not any(x==0 for x,y in os)).most_common())
print(bad[:10])
