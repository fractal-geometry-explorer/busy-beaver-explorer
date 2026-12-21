import os, subprocess, time, sys
from concurrent.futures import ThreadPoolExecutor
ck=os.environ.get("LR_CKPT","."); dl=float(os.environ.get("LR_DEADLINE","1e18")); CAP="50000000"
jobs=[l.split() for l in open("jobs.txt") if l.strip()]
res={}
rf=os.path.join(ck,"results.txt")
if os.path.exists(rf):
    for l in open(rf):
        x=l.split()
        if len(x)>5: res[(x[0],x[1],x[2][3:],x[3][2:])]=l
def save():
    t=rf+".tmp"; open(t,"w").write("".join(res.values())); os.replace(t,rf)
    n=sum(1 for v in res.values() if " NONHALT " in v)
    t=os.path.join(ck,"PROGRESS.tmp"); open(t,"w").write("%d of %d done, %d NONHALT\n"%(len(res),len(jobs),n)); os.replace(t,os.path.join(ck,"PROGRESS"))
def run(j):
    out=subprocess.run(["./fwdec",j[0],j[1],j[2],j[3],CAP],capture_output=True,text=True).stdout
    return j,out
todo=[j for j in jobs if tuple(j) not in res]
last=time.time()
with ThreadPoolExecutor(2) as ex:
    for r in ex.map(run,todo):
        if r is None: continue
        j,out=r
        if out.strip(): res[tuple(j)]=out
        if time.time()-last>180: save(); last=time.time()
save()
sys.exit(0)
