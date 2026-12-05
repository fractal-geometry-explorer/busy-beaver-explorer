#!/usr/bin/env python3
"""Heuristic closed-set screen on a PR 68 reduced system.
Abstraction alpha_(a,C): mode, the top a elements of each stack with counts capped at C, and whether more lie below.
A = alpha(orbit). Concrete samples with alpha in A are made by redrawing capped counts and swapping the tails
below the top a elements with tails from other orbit states (each side separately, then both); only valid
states are kept (DeepMind's guard). One reduced step each: a halt or an alpha outside A shows that no closed
set at this abstraction level (seeded by the orbit) exists without describing deeper structure."""
import os, sys, random, json, collections
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import svc
from ana import load
mdir=sys.argv[1]; a=int(sys.argv[2]); C=int(sys.argv[3]); per=int(sys.argv[4]) if len(sys.argv)>4 else 3
random.seed(1)
orb,_=load(os.environ.get('OSWS_OUT','.')+f'/orbit/O_{mdir[2:]}.txt')
S=[s for _,s,_ in orb]
def cap(xs): return tuple((t,min(c,C)) for t,c in xs[:a]), len(xs)>a
import re as _re
_src=open(os.environ.get('CRYPTIDS','/home/user/up/cryptids')+f'/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/{mdir}/Proof.lean').read()
STRUCT='R' if _re.search(r'^def guardSpec.*?dfa := \.(left|right)Side', _src, _re.S|_re.M).group(1)=='right' else 'L'
ONE=len(sys.argv)>6 and sys.argv[6]=='one'
def alpha(s):
    if ONE: return (s[0],)+(cap(s[2]) if STRUCT=='R' else cap(s[1]))
    return (s[0],)+cap(s[1])+cap(s[2])
A=set(map(alpha,S))
byA=collections.defaultdict(list)
for s in S: byA[alpha(s)].append(s)
def redraw(xs):
    return tuple((t,c if i>=a or c<C else random.randint(C,C+12)) for i,(t,c) in enumerate(xs))
tails=[x for x in S]
modes_,tl_,tr_=svc.toks(mdir)
def rnd_list(ts):
    n=random.randint(a+1,a+6)
    return tuple((random.choice(ts),random.choice([0,0,1,1,2,3,random.randint(0,12)])) for _ in range(n))
def rnd_state(): return (None,rnd_list(tl_),rnd_list(tr_))
rounds=[]; halts=[]; total=0; newk=list(byA)
for rnd in range(int(sys.argv[5]) if len(sys.argv)>5 else 25):
    samples=[]
    for k in newk:
        for _ in range(per):
            s=random.choice(byA[k]); o=random.choice(tails) if random.random()<0.5 else rnd_state()
            m,L,R=s
            which=random.choice(['L','R','LR','cnt'])
            L2=redraw(L); R2=redraw(R)
            if 'L' in which and len(L)>a and len(o[1])>a: L2=L2[:a]+o[1][a:]
            if 'R' in which and len(R)>a and len(o[2])>a: R2=R2[:a]+o[2][a:]
            if ONE:
                pl=rnd_list(tl_ if STRUCT=='R' else tr_)[:random.randint(0,6)] if random.random()<0.6 else (o[1] if STRUCT=='R' else o[2])
                if STRUCT=='R': L2=pl
                else: R2=pl
            samples.append((m,L2,R2))
        samples.append(random.choice(byA[k]))
    samples=list(dict.fromkeys(samples))
    res=svc.run(mdir,samples,k=1)
    total+=len(samples); added=set()
    for s0,(v,kind,x) in zip(samples,res):
        if not v: continue
        if kind=='HALT': halts.append(svc.fmt(s0)); continue
        k=alpha(x)
        if k not in A: A.add(k); added.add(k)
        if len(byA[k])<20: byA[k].append(x)
    rounds.append(len(added)); newk=list(added) if added else []
    if halts or not added: break
print(json.dumps({'one_sided':ONE,'machine':mdir[2:].replace('HHH','---'),'a':a,'C':C,'abstract_states':len(A),'samples':total,
  'rounds_new_states':rounds,'closed':(not halts and rounds[-1]==0),'halts':len(halts),'halt_examples':[h[:300] for h in halts[:4]]}))
