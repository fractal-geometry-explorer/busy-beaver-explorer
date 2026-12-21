# fwnamed on every open holdout, both directions, grid of (window, prefix, depth). Configurations dominated by one
# that already derives a halt are skipped (a smaller window, prefix or depth only coarsens the abstraction).
import os, subprocess, time, sys, itertools
from concurrent.futures import ThreadPoolExecutor
ck=os.environ.get("LR_CKPT","."); TO=10
GRID=sorted(itertools.product([4,16,32],[8,12,16],[2,3,5]),key=lambda g:(-g[0]-g[1]-4*g[2]))
ms=[l.strip() for l in open("open501.txt") if l.strip()]
if len(sys.argv)>1: ms=ms[:int(sys.argv[1])]
jobs=[(m,d) for m in ms for d in "LR"]
res={}; rf=os.path.join(ck,"named.txt")
if os.path.exists(rf):
    for blk in open(rf).read().split("\n\n"):
        if blk.strip(): x=blk.split(); res[(x[0],x[1])]=blk.strip()+"\n\n"
def save():
    t=rf+".tmp"; open(t,"w").write("".join(res.values())); os.replace(t,rf)
    n=sum(v.count("NONHALT") for v in res.values())
    t=os.path.join(ck,"PROGRESS.tmp"); open(t,"w").write("%d of %d done, %d NONHALT runs\n"%(len(res),len(jobs),n)); os.replace(t,os.path.join(ck,"PROGRESS"))
def run(j):
    m,d=j; halts=[]; out=[]
    for (tw,k,dep) in GRID:
        if any(tw<=h[0] and k<=h[1] and dep<=h[2] for h in halts): continue
        try:
            o=subprocess.run(["./fwnamed",m,d,str(tw),str(k),str(dep),"3000000"],capture_output=True,text=True,timeout=TO,env=dict(os.environ,T0="1000000",MAXCLS="400000")).stdout.split()
            r=o[7] if len(o)>7 and o[6]==":" else ("SEEDHALT" if "HALTS" in o else ("NOSEED" if "NOSEED" in o else "ERR"))
        except subprocess.TimeoutExpired: r="TIMEOUT"
        if r=="HALT-REACHABLE": halts.append((tw,k,dep))
        out.append("%d,%d,%d=%s"%(tw,k,dep,r))
        if r in ("NOSEED","SEEDHALT"): break
    return j,"%s %s %s\n\n"%(m,d," ".join(out))
todo=[j for j in jobs if j not in res]; last=time.time()
with ThreadPoolExecutor(4) as ex:
    futs=[ex.submit(run,j) for j in todo]
    from concurrent.futures import as_completed
    for f in as_completed(futs):
        j,line=f.result(); res[j]=line
        if time.time()-last>180: save(); last=time.time()
save(); sys.exit(0)
