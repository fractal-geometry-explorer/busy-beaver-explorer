# For each (machine, direction) and each K: smallest window TW (1..56) at which no halt is derived within the cap,
# by bisection (a larger window or prefix only refines the abstraction), and the result at that window.
import os, subprocess, time, sys
from concurrent.futures import ThreadPoolExecutor
ck=os.environ.get("LR_CKPT","."); CAP="20000000"; KS=["8","12","16"]
cands=[l.split() for l in open("cands.txt") if l.strip()]
jobs=[(m,d,k) for k in KS for (m,d) in cands]
res={}; rf=os.path.join(ck,"bsearch.txt")
if os.path.exists(rf):
    for l in open(rf):
        x=l.split()
        if len(x)>=5: res[(x[0],x[1],x[2])]=l
def save():
    t=rf+".tmp"; open(t,"w").write("".join(res.values())); os.replace(t,rf)
    n=sum(1 for v in res.values() if "NONHALT" in v)
    t=os.path.join(ck,"PROGRESS.tmp"); open(t,"w").write("%d of %d done, %d NONHALT\n"%(len(res),len(jobs),n)); os.replace(t,os.path.join(ck,"PROGRESS"))
def probe(m,d,tw,k):
    out=subprocess.run(["./fwdec",m,d,str(tw),k,CAP],capture_output=True,text=True).stdout.split()
    return out[5] if len(out)>5 else "ERR", " ".join(out[6:10])
def run(j):
    m,d,k=j; lo,hi=0,56; r,info=probe(m,d,hi,k)   # lo: halts (TW=0 stands for "below 1"), hi: does not halt within cap
    if r=="HALT-REACHABLE": return j,"%s %s %s minTW>56 HALT\n"%(m,d,k)
    best=(r,info)
    while hi-lo>1:
        mid=(lo+hi)//2; r,info=probe(m,d,mid,k)
        if r=="HALT-REACHABLE": lo=mid
        else: hi=mid; best=(r,info)
    return j,"%s %s %s minTW=%d %s %s\n"%(m,d,k,hi,best[0],best[1])
todo=[j for j in jobs if j not in res]; last=time.time()
with ThreadPoolExecutor(2) as ex:
    for j,line in ex.map(run,todo):
        res[j]=line
        if time.time()-last>180: save(); last=time.time()
save(); sys.exit(0)
