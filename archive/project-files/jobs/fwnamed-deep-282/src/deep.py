# Second stage of the fwnamed screen: for each direction left undecided, walk up from the smallest setting that
# is not known to derive a halt, with 100 s, 20 million top configurations and 2 million classes per run.
# A direction stops at the first closure or after two runs that hit a limit.
import os, subprocess, time, sys, itertools
from concurrent.futures import ThreadPoolExecutor, as_completed
ck=os.environ.get("LR_CKPT","."); TO=100
GRID=sorted(itertools.product([4,16,32],[8,12,16],[2,3,5]),key=lambda g:(g[0]+g[1]+4*g[2],g))
jobs=[]
for l in open("prev.txt"):
    x=l.split(); rs=dict((tuple(map(int,y.split('=')[0].split(','))),y.split('=')[1]) for y in x[2:])
    if list(rs.values())[0]=='HALT-REACHABLE' or 'NOSEED' in rs.values() or 'SEEDHALT' in rs.values(): continue
    jobs.append((x[0],x[1],tuple(g for g in rs if rs[g]=='HALT-REACHABLE')))
res={}; rf=os.path.join(ck,"deep.txt")
if os.path.exists(rf):
    for l in open(rf):
        x=l.split()
        if len(x)>=2: res[(x[0],x[1])]=l
def save():
    t=rf+".tmp"; open(t,"w").write("".join(res.values())); os.replace(t,rf)
    n=sum(v.count("NONHALT") for v in res.values())
    t=os.path.join(ck,"PROGRESS.tmp"); open(t,"w").write("%d of %d directions done, %d NONHALT runs\n"%(len(res),len(jobs),n)); os.replace(t,os.path.join(ck,"PROGRESS"))
def run(j):
    m,d,h0=j; halts=list(h0); out=[]; lim=0
    for (tw,k,dep) in GRID:
        if any(tw<=h[0] and k<=h[1] and dep<=h[2] for h in halts): continue
        try:
            o=subprocess.run(["./fwnamed",m,d,str(tw),str(k),str(dep),"20000000"],capture_output=True,text=True,timeout=TO,env=dict(os.environ,T0="1000000",MAXCLS="2000000")).stdout.split()
            r=o[7] if len(o)>7 and o[6]==":" else "ERR"
            info=" ".join(y for y in o if y.startswith(("classes=","top="))) if r=="NONHALT" else ""
        except subprocess.TimeoutExpired: r="TIMEOUT"; info=""
        out.append("%d,%d,%d=%s%s"%(tw,k,dep,r,("["+info.replace(" ",";")+"]") if info else ""))
        if r=="HALT-REACHABLE": halts.append((tw,k,dep))
        elif r=="NONHALT": break
        else:
            lim+=1
            if lim>=2: break
    return (m,d),"%s %s %s\n"%(m,d," ".join(out))
todo=[j for j in jobs if (j[0],j[1]) not in res]; last=time.time()
with ThreadPoolExecutor(3) as ex:
    for f in as_completed([ex.submit(run,j) for j in todo]):
        k,line=f.result(); res[k]=line
        if time.time()-last>180: save(); last=time.time()
save(); sys.exit(0)
