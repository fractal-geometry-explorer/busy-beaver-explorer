import subprocess,random,sys
from collections import Counter
random.seed(1); C=Counter()
for it in range(150):
    ds=[random.randint(0,4) for _ in range(random.randint(1,7))]
    r=3*random.randint(1,5)
    out=subprocess.run(["./nest",str(r),",".join(map(str,ds)),"0001","400000","1"],capture_output=True,text=True).stdout.split("\n")
    cnt=0; events=[]
    for line in out:
        if not line.startswith("E"): continue
        _,nn,rr,dd,TT=line.split()
        if int(rr)%3: continue
        if TT!="0001": break
        L=[int(x) for x in dd.split(",")] if dd!="-" else []
        if L and all(x%2 for x in L): events.append(cnt)
        cnt+=1
    if len(events)>=2:
        C[tuple((events[i+1]-events[i])%2 for i in range(len(events)-1))[:4]]+=1
print(C)
