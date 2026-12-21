#!/usr/bin/env python3
"""Round-robin FAR driver over mxdys's TM/FAR main.exe ('exec' mode).
usage: driver.py EXE MACHINES ACTIONS_DEFAULT ACTIONS_EXT WORKDIR [--shard k/K] [--procs 4] [--chunk 8]
Each machine gets its own random permutation of actions (default and extended interleaved).
Round r runs action r on every still-unsolved machine. Solved lines go to WORKDIR/solved.txt.
Progress (machine -> next action index) is kept in WORKDIR/state.json so the run can restart."""
import sys, os, json, random, subprocess, time, tempfile
from concurrent.futures import ThreadPoolExecutor
a=sys.argv
exe,mf,adf,aef,wd=a[1:6]
opt=dict(zip(a[6::2],a[7::2]))
procs=int(opt.get('--procs',4)); chunk=int(opt.get('--chunk',8))
k,K=map(int,opt.get('--shard','0/1').split('/'))
os.makedirs(wd,exist_ok=True)
ms=[l.split()[-1] for l in open(mf) if l.strip()]
ms=[m for i,m in enumerate(sorted(set(ms))) if i%K==k]
ad=[l.strip() for l in open(adf) if l.strip()]; ae=[l.strip() for l in open(aef) if l.strip()]
stf=os.path.join(wd,'state.json'); solf=os.path.join(wd,'solved.txt')
st=json.load(open(stf)) if os.path.exists(stf) else {'pos':{m:0 for m in ms}}
solved=set(l.split()[0] for l in open(solf)) if os.path.exists(solf) else set()
def perm(m):
    r=random.Random(m); x=ad[:]; y=ae[:]; r.shuffle(x); r.shuffle(y)
    out=[]
    for i in range(max(len(x),len(y))):
        if i<len(x): out.append(x[i])
        if i<len(y): out.append(y[i])
    return out
P={m:perm(m) for m in ms}
def run(lines):
    with tempfile.NamedTemporaryFile('w',delete=False,dir=wd,suffix='.job') as f:
        f.write('\n'.join(lines)+'\n'); fn=f.name
    t=time.time()
    p=subprocess.run([exe,'exec',fn],capture_output=True,text=True,cwd=wd)
    os.unlink(fn)
    errl=p.stderr.splitlines(); failed=set()
    for i,l in enumerate(errl):
        if l.startswith('failed:') and i+1<len(errl): failed.add(errl[i+1].strip())
    ok=[l for l in lines if l not in failed] if p.returncode==0 else []
    return ok,time.time()-t,p.returncode
rnd=0
while True:
    todo=[(m,P[m][st['pos'][m]]) for m in ms if m not in solved and st['pos'][m]<len(P[m])]
    if not todo: break
    jobs=[f'{m} {act}' for m,act in todo]
    batches=[jobs[i:i+chunk] for i in range(0,len(jobs),chunk)]
    with ThreadPoolExecutor(procs) as ex:
        for ok,dt,rc in ex.map(run,batches):
            for l in ok:
                m=l.split()[0]
                if m not in solved:
                    solved.add(m); open(solf,'a').write(l+'\n'); print('SOLVED',l,flush=True)
    for m,_ in todo: st['pos'][m]+=1
    json.dump(st,open(stf+'.tmp','w')); os.replace(stf+'.tmp',stf)
    rnd+=1; print(time.strftime('%H:%M:%S'),'round',rnd,'solved',len(solved),'of',len(ms),flush=True)
