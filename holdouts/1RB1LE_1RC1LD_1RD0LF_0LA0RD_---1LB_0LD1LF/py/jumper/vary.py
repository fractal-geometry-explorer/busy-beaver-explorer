"""Rerun every Z-overflow boundary with all values of the low BITS digits of L.
usage: SEGNEAR=/tmp/segnear python3 vary.py jumps.jsonl BUDGET BITS   (jumps.jsonl from JUMPS=jumps.jsonl jumper.py ...)
For each jump after which Z overflows before L fills, writes L = (L with its low BITS digits replaced by v) for every v,
runs BUDGET steps with c/segnear.c and reports how each run ended and which left-of-head patterns occurred (010 = halt)."""
import json, subprocess, sys, os, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0,'.')
from jump import Cfg
from jumper import writeL
J=[json.loads(l) for l in open(sys.argv[1])]
def dbits(d): return 1 if d[0]=='b' else 2
BUD=int(float(sys.argv[2])); BITS=int(sys.argv[3])
def one(args):
    X,B=args
    r=subprocess.run([os.environ['SEGNEAR'],X.tape,str(X.org),str(B),'D',str(B),str(10**15),str(BUD),'1'],capture_output=True,text=True,env=dict(os.environ,NEAR='1'))
    pats={}
    for l in r.stderr.split('\n'):
        if l and not l.startswith('CTX'): k,v=l.split(); pats[k]=int(v)
    return r.stdout.split()[0], pats
out=[]
for i,j in enumerate(J[:-1]):
    cap=1<<sum(dbits(d) for d in j['digits']); room=cap-1-j['z']; left=(1<<j['m'])-1-j['iL']
    if room>=left: continue
    X0=Cfg(j['tape'],j['org']); m=j['m']; t0=time.time()
    base=j['iL']&~((1<<BITS)-1)
    jobs=[(writeL(X0,m,base|v),j['B']) for v in range(1<<BITS) if base|v < (1<<m)-1-room-100]
    with ThreadPoolExecutor(4) as ex: res=list(ex.map(one,jobs))
    kinds=set(r[0] for r in res); allp={}
    for _,p in res:
        for k,v in p.items(): allp[k]=allp.get(k,0)+(v>0)
    line=f"jump {i} n={j['n']} t={j['t']:.3e} variants={len(jobs)} end={kinds} patterns(variants seen)={sorted(allp.items())} {time.time()-t0:.0f}s"
    print(line,flush=True); out.append(line)
