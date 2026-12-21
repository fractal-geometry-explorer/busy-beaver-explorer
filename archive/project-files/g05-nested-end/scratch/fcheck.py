import subprocess,random,sys,re
sys.argv=["x","1","0","0"]
from stok import stoks
exec(open("pi.py").read().split("for it in range")[0])
from collections import Counter,defaultdict
def f(L):
    s=list(L)
    while s and s[-1]==1: s.pop()
    return 1 if (s and s[-1]==0) else 0
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 7); st=defaultdict(Counter)
import sys as _s
for it in range(80):
    m=random.randint(1,10); ds=[1]+[random.choice([1,1,1,3,5,7]) for _ in range(m-1)]
    r=6*random.randint(0,3)+6
    out=subprocess.run(["./nest",str(r),",".join(map(str,ds)),"0001","300000","1"],capture_output=True,text=True).stdout.split("\n")
    prevS=""
    for line in out:
        if not line.startswith("E"): continue
        _,nn,rr,dd,TT=line.split()
        if int(rr)%3: continue
        S=stoks(TT[1:]); k=kind(S)
        L=[int(x) for x in dd.split(",")] if dd!="-" else []
        if not L: continue
        ao=all(x%2 for x in L)
        t=S.split()
        sub=k
        if k=="X": sub="X"+str((int(t[0][1:])-1)//3>0)
        st[sub]["allodd" if ao else "f=%d"%f(L)]+=1
        if sub=="V" and not ao and f(L)==0: print("Vexc",r,ds,nn,rr,dd,S[:80],prevS[:80])
        prevS=S
for k in sorted(st): print(k,dict(st[k]))
