import subprocess,random,sys,re
from stok import stoks
from collections import Counter,defaultdict
random.seed(int(sys.argv[1])); stats=defaultdict(Counter)
def kind(S):
    t=S.split()
    if t==["D0","o"]: return "P"
    if t[:2]==["D1","o"]: return "Y" if len(t)>2 and t[2][0]=="A" else "U"
    if t[:2]==["A1","o"]: return "V"
    m=re.fullmatch(r"([DHA])(\d+)",t[0])
    if m and m.group(1)=="D":
        n=int(m.group(2))
        if n%3==1: return "X"
        if n%3==0: return "M"
        # word first: look at next non-word
        return "W:"+kind(" ".join(t[1:])) if len(t)>1 else "W"
    return t[0][0]+("" if len(t)<2 else "")
for it in range(int(sys.argv[2])):
    m=random.randint(1,10); ds=[1]+[random.choice([1,1,1,3,5,7]) for _ in range(m-1)]
    r=6*random.randint(0,3)+6
    out=subprocess.run(["./nest",str(r),",".join(map(str,ds)),"0001",sys.argv[3],"1"],capture_output=True,text=True).stdout.split("\n")
    for line in out:
        if not line.startswith("E"): continue
        _,nn,rr,dd,TT=line.split()
        if int(rr)%3: continue
        k=kind(stoks(TT[1:]))
        L=[int(x) for x in dd.split(",")] if dd!="-" else []
        stats[k][((sum(L)+len(L))%2, (int(rr)//3)%2)]+=1
for k in sorted(stats): print(k,dict(stats[k]))
