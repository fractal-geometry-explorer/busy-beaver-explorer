import subprocess,random,sys,re,itertools
from stok import stoks
random.seed(1); rows=set()
def kind(S):
    t=S.split()
    if t[:2]==["D1","o"] and len(t)>2 and t[2][0]=="A": return 1
    m=re.fullmatch(r"D(\d+)",t[0])
    if m and int(m.group(1))%3==1 and t[1:2]!=["o"]: return 0
    return None
for it in range(60):
    m=random.randint(1,12); ds=[1]+[random.choice([1,1,1,3,5]) for _ in range(m-1)]
    r=6*random.randint(0,3)+6
    out=subprocess.run(["./nest",str(r),",".join(map(str,ds)),"0001","300000","1"],capture_output=True,text=True).stdout.split("\n")
    for line in out:
        if not line.startswith("E"): continue
        _,n,rr,dd,TT=line.split()
        if int(rr)%3: continue
        k=kind(stoks(TT[1:]))
        if k is None: continue
        L=[int(x) for x in dd.split(",")] if dd!="-" else []
        f=[1,len(L)%2,sum(L)%2,(int(rr)//3)%2,sum(1 for x in L if x==0)%2,sum(x//2 for x in L)%2,sum(i*x for i,x in enumerate(L))%2, sum(i for i,x in enumerate(L) if x%2==0)%2, sum(L[i]*(len(L)-i) for i in range(len(L)))%2]
        rows.add((tuple(f),k))
print(len(rows))
names=["1","len","sum","r/3","#0","sum d//2","sum i*d","sum i (even)","sum d*(n-i)"]
F=len(names)
for mask in range(1,1<<F):
    ok=True; c=None
    for f,k in rows:
        v=sum(f[i] for i in range(F) if mask>>i&1)%2
        if v!=k: ok=False; break
    if ok: print("invariant:", " + ".join(names[i] for i in range(F) if mask>>i&1))
