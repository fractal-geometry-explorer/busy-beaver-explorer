import subprocess,random,sys,re
from stok import stoks
from collections import Counter,defaultdict
random.seed(int(sys.argv[1])); D=defaultdict(Counter)
def kind(S):
    t=S.split()
    if t[:2]==["D1","o"]: return "Y" if len(t)>2 and t[2].startswith("A") else "U"
    if t[0].startswith("D"):
        n=int(t[0][1:]); return {0:"P" if t[1:2]==["o"] else "M",1:"X",2:"W"}[n%3] if not (n==0) else ("P" if t[1:2]==["o"] else "D0?")
    return t[0][0]
for it in range(int(sys.argv[2])):
    m=random.randint(1,12)
    ds=[random.randint(0,6) for _ in range(m)]
    r=3*random.randint(1,8)
    out=subprocess.run(["./nest",str(r),",".join(map(str,ds)),"0001",sys.argv[3],"1"],capture_output=True,text=True).stdout.split("\n")
    for line in out:
        if not line.startswith("E"): continue
        _,n,rr,dd,TT=line.split()
        if int(rr)%3: continue
        S=stoks(TT[1:]); k=kind(S)
        L=[int(x) for x in dd.split(",")] if dd!="-" else []
        feats=(len(L)%2, sum(L)%2, sum(1 for x in L if x%2==0)%2, int(rr)%2, sum(x//2 for x in L)%2)
        D[k][feats]+=1
for k in D:
    print(k, sorted(D[k].items()))
