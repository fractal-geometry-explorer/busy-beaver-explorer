#!/usr/bin/env python3
"""summarize.py RESULTS_DIR OUT.json : collect the per-machine outputs of run_one.sh into one JSON list."""
import sys, json, math, os
out=[]
here=os.path.dirname(os.path.abspath(__file__))
for m in open(os.path.join(here,'machines.txt')).read().split():
    d=os.path.join(sys.argv[1],m)
    st,tu,h,lo,hi=map(int,open(d+'/run.txt').read().split())
    sc=[list(map(int,l.split())) for l in open(d+'/scaling.txt')]
    ex=list(map(int,open(d+'/exact.txt').read().split()))
    L=json.loads(open(d+'/levels.txt').readline())
    skel=[s[2]+2*s[1] for s in sc]   # top-level length + two per symbol
    beta=math.log(skel[2]/skel[0])/math.log(sc[2][0]/sc[0][0])
    C=json.loads(open(d+'/coarse.txt').readline())
    L['tolerant']={k:C[k] for k in ('landmarks','landmark_share','landmark_kinds','glue_kinds','counter_share','counter_phases','phase_loops')}
    import subprocess
    P=subprocess.run([sys.executable,os.path.join(here,'program.py'),d+'/phases.json'],capture_output=True,text=True).stdout
    L['program']=json.loads(P.splitlines()[0])
    L.update(machine=m,steps=st,halted=bool(h),tape=hi-lo+1,exact_size=ex[4],skeleton=L['top']+2*L['rules'],
             skeleton_exponent=round(beta,2))
    out.append(L)
json.dump(out,open(sys.argv[2],'w'),indent=1)
for L in sorted(out,key=lambda L:-L['tolerant']['counter_share']):
    print(f"{L['machine']} steps={L['steps']:.1e} tok={L['tokens']:.1e} skel={L['skeleton']} beta={L['skeleton_exponent']} exact={L['exact_size']} depth={L['depth']} counter={L['counter_share']} ({L['counter_phases']}) loops1={L['in_loops'].get('1',0)} loops2={L['in_loops'].get('2',0)} resid={L['residual_params']} tol={L['tolerant']['counter_share']} ({L['tolerant']['counter_phases']}) kinds={L['tolerant']['landmark_kinds']} lshare={L['tolerant']['landmark_share']} ins={L['program']['instructions']} exits={L['program']['exits']} carried={L['program']['carried']}/{L['program']['new']}")
