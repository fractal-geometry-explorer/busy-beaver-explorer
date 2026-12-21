import random, sys
from fit import family
random.seed(2)
N1=[0,1,2,3,4,5,'n']; M1=[0,1,2,3,'m']; R1=[0,1,2,3,4,5,'a']; R2=[0,1,2,3,'b']
for n1 in N1:
  for m1 in M1:
    if (n1==1): continue  # n1=1 non-canonical with a level to the left
    for r1 in R1:
      for r2 in R2:
        bigs=[v for v in (n1,m1,r1,r2) if isinstance(v,str)]
        res=family([(n1,m1)],[r1,r2],bigs,samples=30 if bigs else 1)
        for r in res: print((n1,m1),(r1,r2),'->',r)
