#!/usr/bin/env python3
"""One-sided closed-set screen. A closed set that describes only the structured side (DeepMind's guard puts its
DFA there) has the form {valid s : (mode, structured side) in X}, with the plain side free. Such a set must
contain every orbit state, so it also contains every valid state that has an orbit state's mode and structured
side and any plain side. If one of those halts (Lean's stepStack returns none on a valid state, which DeepMind's
step_none_halts makes a halt of the machine), no one-sided closed set exists. We try short plain sides
(up to maxLen elements, counts up to maxC) against a sample of orbit states."""
import os, sys, itertools, json, random, re
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import svc
from ana import load
mdir=sys.argv[1]; maxLen=int(sys.argv[2]); maxC=int(sys.argv[3]); nsamp=int(sys.argv[4])
random.seed(2)
src=open(os.environ.get('CRYPTIDS','/home/user/up/cryptids')+f'/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/{mdir}/Proof.lean').read()
side=re.search(r'^def guardSpec.*?dfa := \.(left|right)Side', src, re.S|re.M).group(1)
struct='R' if side=='right' else 'L'
modes,tl,tr=svc.toks(mdir)
ptoks=tl if struct=='R' else tr
orb,_=load(os.environ.get('OSWS_OUT','.')+f'/orbit/O_{mdir[2:]}.txt')
S=[s for _,s,_ in orb]
short=sorted(S,key=lambda s:len(s[1])+len(s[2]))
samp=list(dict.fromkeys(random.sample(S,min(nsamp//2,len(S)))+short[:nsamp//2]))
el=[(t,c) for t in ptoks for c in range(maxC+1)]
P=[w for n in range(maxLen+1) for w in itertools.product(el,repeat=n)]
cands=[]
for o in samp:
    for w in P:
        cands.append((o[0],w,o[2]) if struct=='R' else (o[0],o[1],w))
cands=list(dict.fromkeys(cands))
res=svc.run(mdir,cands,k=1)
valid=sum(1 for r in res if r[0]); halts=[svc.fmt(s) for s,r in zip(cands,res) if r[0] and r[1]=='HALT']
print(json.dumps({'machine':mdir[2:].replace('HHH','---'),'structured_side':struct,'orbit_states_tried':len(samp),
  'plain_words':len(P),'valid_combinations':valid,'halting_combinations':len(halts),
  'one_sided_closed_set_possible':len(halts)==0,'examples':[h[:240] for h in sorted(halts,key=len)[:3]]}))
