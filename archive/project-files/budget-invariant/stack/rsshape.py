import random, sys
from gen import events
from collections import Counter
random.seed(int(sys.argv[2]))
vals=[0,1,2,3,4,5,6,7,9,12,20]
sh=Counter(); ex={}
for _ in range(int(sys.argv[1])):
    s=[(random.choice([0,1,2,2,2,3,4,5,6,8]), random.choice(vals)) for _ in range(random.randint(1,6))]
    for e in events(s,[],maxst=3*10**5,maxev=400):
        if e[1] in('HALT','EDGE'): break
        rs=e[2]
        if rs:
            k=tuple(min(r,6) for r in rs)
            sh[k]+=1; ex.setdefault(k,(s,e))
for k,v in sorted(sh.items()): print(k,v,ex[k][1][1][:3])
