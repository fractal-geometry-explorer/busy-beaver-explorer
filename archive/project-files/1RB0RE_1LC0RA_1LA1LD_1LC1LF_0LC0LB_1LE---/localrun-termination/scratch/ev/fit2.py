import sys, random, itertools
from evf import F
q='ABCDEF'.index(sys.argv[1]); t=int(sys.argv[2]); l=int(sys.argv[3]); pre=eval(sys.argv[4]); nr=int(sys.argv[5]) if len(sys.argv)>5 else 3
for rest in itertools.product(range(0,6),repeat=nr):
    Y=list(pre)+list(rest)
    while Y and Y[-1]==0: Y.pop()
    r=F(q,t,l,Y)
    if r[0] in ('HALT','RIGHT','FUEL'): print(Y,r); continue
    q2,l2,Y2=r[0]
    print(Y,'->',q2,l2,Y2,'steps',r[1],'reach',r[2])
