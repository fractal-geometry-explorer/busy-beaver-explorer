import subprocess,random,sys
from emap import E
from stok import stoks
from collections import Counter
random.seed(int(sys.argv[1]))
C=Counter(); shown=Counter()
pool=[(12,"1,1,1,1,1,1,1,1","0001")]
for it in range(int(sys.argv[2])):
    r,ds,T=random.choice(pool)
    if random.random()<0.5:
        j=random.randint(0,3); dl=[random.choice([1,1,3,5])]+[random.choice([1,1,1,3,5,7]) for _ in range(random.randint(0,6))]
        r=6*j+6; ds=",".join(map(str,dl))
    out=subprocess.run(["./nest",str(r),ds,T,"30000","1"],capture_output=True,text=True).stdout.split("\n")
    prev=None
    for line in out:
        if line.startswith("HALT"): C["HALT"]+=1; print("HALT",r,ds,T); break
        if not line.startswith("E"): continue
        _,n,rr,dd,TT=line.split()
        if int(rr)%3: prev=None; continue   # skip internal left-end events
        if prev:
            pr,pd,pT=prev
            e=E(pT)
            if len(e)>=3 and e[1]==TT: C["E"]+=1
            else:
                # is TT = words + something?
                k="other"
                if TT.endswith(pT[1:]) : k="prepend"
                elif len(e)>=3 and TT.endswith(e[1][1:]): k="prepend-after-E"
                C[k]+=1
                if shown[k]<4: shown[k]+=1; print(k,"|",pr,pd[:30],stoks(pT[1:])[:80],"=>",rr,dd[:30],stoks(TT[1:])[:80], "| E gives", stoks(e[1][1:])[:60] if len(e)>=3 else e)
        prev=(rr,dd,TT)
        if len(TT)<300 and random.random()<0.05: pool.append((int(rr),dd if dd!="-" else "0",TT))
print(C)
