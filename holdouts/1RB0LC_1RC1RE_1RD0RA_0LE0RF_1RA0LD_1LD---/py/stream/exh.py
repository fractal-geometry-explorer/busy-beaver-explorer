import subprocess,itertools,sys,re
from stok import stoks
from collections import Counter
C=Counter(); bad=[]
def kind(S):
    t=S.split()
    if t==["D0","o"]: return "P"
    if t[:2]==["D1","o"]: return "Y" if len(t)>2 and t[2][0]=="A" else "U"
    m=re.fullmatch(r"([DHA])(\d+)",t[0])
    if m and m.group(1)=="D": return {0:"M",1:"X",2:"W"}[int(m.group(2))%3]
    return t[0][0]
L=int(sys.argv[1]); digs=list(map(int,sys.argv[2].split(",")))
for j in range(int(sys.argv[3])):
  for n in range(0,L+1):
    for tail in itertools.product(digs,repeat=n):
        ds=[1]+list(tail)
        r=6*j+6
        out=subprocess.run(["./nest",str(r),",".join(map(str,ds)),"0001","600000","1"],capture_output=True,text=True).stdout.split("\n")
        started=False
        for line in out:
            if line.startswith("HALT"): bad.append(("HALT",j,ds)); break
            if not line.startswith("E"): continue
            _,nn,rr,dd,TT=line.split()
            if int(rr)%3: continue
            S=stoks(TT[1:]); k=kind(S)
            if k!="P": started=True
            if started and k=="P": C["ended"]+=1; break
            Ld=[int(x) for x in dd.split(",")] if dd!="-" else []
            if Ld and all(x%2 for x in Ld):
                key=(k,int(rr)%2,Ld[0]==1)
                C[key]+=1
                if k not in ("X","P"): bad.append((key,j,ds,nn,dd))
        else: C["notended"]+=1
    print(j,n,dict(C),len(bad),flush=True)
print(C); print(bad[:20])
