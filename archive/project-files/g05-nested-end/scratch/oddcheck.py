import subprocess,random,sys,re
from stok import stoks
from collections import Counter
random.seed(int(sys.argv[1])); K=Counter(); tot=Counter()
def kind(S):
    t=S.split()
    k=" ".join(t[:3]) if t[:2]==["D1","o"] else t[0]
    return re.sub(r"\d+",lambda m: m.group(0) if int(m.group(0))<=2 else ("b%d"%(int(m.group(0))%3)),k)
for it in range(int(sys.argv[2])):
    m=random.randint(1,12)
    ds=[random.randint(0,6) for _ in range(m)]
    r=3*random.randint(1,8)
    out=subprocess.run(["./nest",str(r),",".join(map(str,ds)),"0001",sys.argv[3],"1"],capture_output=True,text=True).stdout.split("\n")
    for line in out:
        if line.startswith("HALT"): print("HALT",r,ds)
        if not line.startswith("E"): continue
        _,n,rr,dd,TT=line.split()
        if int(rr)%3: continue
        S=stoks(TT[1:]); k=kind(S)
        tot[k]+=1
        if dd!="-" and all(int(x)%2 for x in dd.split(",")): K[k+(" r-even" if int(rr)%2==0 else " r-odd")]+=1
print("all-odd states by kind:"); 
for k,c in K.most_common(): print(c,k)
print("totals:",tot.most_common(12))
