import random, sys
from gen import events
from collections import Counter
random.seed(int(sys.argv[2]))
vals=[0,1,2,3,4,5,6,7,9,12,20]
seen=Counter(); ex={}
for _ in range(int(sys.argv[1])):
    s=[(random.choice([0,1,2,2,2,3,4,5,6,8]), random.choice(vals)) for _ in range(random.randint(1,5))]
    ev=events(s,[],maxst=2*10**5,maxev=300)
    for e in ev:
        if e[1] in('HALT','EDGE'): print('!!',s,e); break
        st,ss,rs=e
        if rs:
            key=(ss[0], ss[1] if len(ss)>1 else None, len(rs), min(rs))
            seen[(ss[0][0]==0 and ss[0][1]==0, ss[1] if len(ss)>1 and ss[0]==(0,0) else '-', min(rs))]+=1
            ex.setdefault((ss[0][0]==0 and ss[0][1]==0, ss[1] if len(ss)>1 and ss[0]==(0,0) else '-', min(rs)),(s,ss,rs))
for k,v in sorted(seen.items(), key=lambda x:-x[1])[:40]: print(k,v, ex[k])
