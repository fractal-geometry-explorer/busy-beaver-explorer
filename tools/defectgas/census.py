# Census: which defects the run's head meets, in which phase, and what each collision does (synthetic, ptable.py).
# usage: g++ -O2 -o tools/defectgas/clhit tools/defectgas/clhit.cpp; python3 tools/defectgas/census.py MACHINE STEPS [G]
import sys,os,subprocess
from tm import parse
from ptable import travel_sets, experiment, embed
M=sys.argv[1];N=sys.argv[2];G=sys.argv[3] if len(sys.argv)>3 else '4'
T=parse(M);TR,TL=travel_sets(T)
out=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'clhit'),M,N,G],capture_output=True,text=True).stdout.strip().split('\n')
obs={}
for l in out:
    if l.startswith('HALT'): print(l);continue
    c,f,k=l.split('\t');d,s,w=k.split()
    if d=='L' and w!='END': w=w[::-1]
    obs[(d,s,w)]=(int(c),int(f))
words={(d,w) for (d,s,w) in obs if w!='END'}
res={}
def outcome(w,d):
    # all arrival states for direction d (d='R' means head moving right, met from left)
    dd=1 if d=='R' else -1;R={}
    for j in range(4):
        x0=-120-j if dd==1 else len(w)+120+j
        tt=embed(w,400);r=tt[x0]
        for s in range(6):
            if (s,r) not in (TR if dd==1 else TL): continue
            e=experiment(T,TR,TL,w,dd,x0,s)
            if e['arrive'] is None: continue
            a='ABCDEF'[e['arrive'][0]]
            if e['halt']: o='HALT'
            elif e['halt'] is None: o='??'
            else: o=('pass' if e['exit']==d else 'reflect')+' -> '+(e['word'] or 'absorbed')
            R[a]=o
    return R
danger=[]
for (d,w) in sorted(words):
    R=outcome(w,d)
    for a,o in R.items():
        c=obs.get((d,a,w),(0,0))
        res[(d,a,w)]=(o,c)
        if o=='HALT': danger.append((d,w,a,c, {b:(obs.get((d,b,w),(0,0))[0],R[b]) for b in R if b!=a}))
print("observed (dir,state,word) with synthetic outcome:")
for (d,s,w),(c,f) in sorted(obs.items(),key=lambda x:-x[1][0]):
    o=res.get((d,s,w),('end of tape' if w=='END' else 'NOT IN SYNTHETIC',None))[0]
    print(f"{c:10d} first {f:11d}  {d} {s} {w:14s} {o}")
print("dangerous clusters (some arrival phase halts):")
for d,w,a,c,oth in danger:
    print(f"  {d} {w}: halts if met by {a} (observed {c[0]}); other phases: {oth}")
