import random, sys
from gen import events
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
N=int(sys.argv[1]); bad=0
from collections import Counter
C=Counter()
for _ in range(N):
    s=[(random.choice([0,0,1,2,2,3,4,5,6,7]), random.randint(0,12)) for _ in range(random.randint(1,4))]
    rs=[random.randint(0,12) for _ in range(random.randint(0,4))]
    ev=events(s,rs,maxst=10**6,maxev=1)
    if not ev or ev[0][1]=='HALT':
        bad+=1; print('FAIL',s,rs,ev[:1]); continue
    C[ev[0][0]//50]+=1
print('bad',bad, sorted(C.items())[:12])
