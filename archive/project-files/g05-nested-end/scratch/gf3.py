import subprocess,random,sys,re
sys.argv=["x","1","0","0"]
from stok import stoks
exec(open("pi.py").read().split("for it in range")[0])
random.seed(5); rows=set()
for it in range(60):
    m=random.randint(1,10); ds=[1]+[random.choice([1,1,1,3,5,7]) for _ in range(m-1)]
    r=6*random.randint(0,3)+6
    out=subprocess.run(["./nest",str(r),",".join(map(str,ds)),"0001","300000","1"],capture_output=True,text=True).stdout.split("\n")
    for line in out:
        if not line.startswith("E"): continue
        _,nn,rr,dd,TT=line.split()
        if int(rr)%3: continue
        k=kind(stoks(TT[1:]))
        if k not in ("X","Y"): continue
        L=[int(x) for x in dd.split(",")] if dd!="-" else []
        if not L: continue
        R=int(rr)
        f=[1,(sum(L)+len(L))%2, R%2, (R//3)%2, L[0]%2, int(L[0]==0), len(L)%2, (L[0]//2)%2, int(len(L)>1 and L[1]%2==0), (R//6)%2]
        rows.add((tuple(f),1 if k=="Y" else 0))
names=["1","sum+len","r%2","r/3","d1%2","d1==0","len","d1//2","d2even","r/6"]
F=len(names); print(len(rows))
for mask in range(1,1<<F):
    if not mask&2: continue
    if all(sum(f[i] for i in range(F) if mask>>i&1)%2==k for f,k in rows):
        print("invariant: phase =", " + ".join(names[i] for i in range(F) if mask>>i&1))
