#!/usr/bin/env python3
"""Find a renaming (modes, tokens, optional L<->R swap) under which two PR 68 reduced systems have the same
step function on all valid states with <= 2 elements per stack and counts <= 3 (checked through Lean's own
stepStack), then test whether the two blank-tape orbits meet."""
import os, sys, itertools, json
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import svc
from ana import load
X,Y=sys.argv[1],sys.argv[2]
def small(mdir, maxLen=2, maxC=3):
    modes,tl,tr=svc.toks(mdir)
    def lists(ts):
        el=[(t,c) for t in ts for c in range(maxC+1)]
        for n in range(maxLen+1): yield from itertools.product(el, repeat=n)
    c=[(m,L,R) for m in modes for L in lists(tl) for R in lists(tr)]
    r=svc.run(mdir,c,k=1)
    return (modes,tl,tr),{s:(x[1],x[2]) for s,x in zip(c,r) if x[0]}
(mx,lx,rx),TX=small(X); (my,ly,ry),TY=small(Y)
def apply(sig,s):
    mm,lm,rm,sw=sig; m,L,R=s
    L2=tuple((lm[t],c) for t,c in L); R2=tuple((rm[t],c) for t,c in R)
    return (mm[m],R2,L2) if sw else (mm[m],L2,R2)
found=None
for sw in (False,True):
    LX,RX=(lx,rx); LY,RY=(ry,ly) if sw else (ly,ry)
    if len(LX)!=len(LY) or len(RX)!=len(RY) or len(mx)!=len(my): continue
    for pl in itertools.permutations(LY):
        lm=dict(zip(LX,pl))
        for pr in itertools.permutations(RY):
            rm=dict(zip(RX,pr))
            # check validity set equality ignoring modes first
            for pm in itertools.permutations(my):
                mm=dict(zip(mx,pm)); sig=(mm,lm,rm,sw); ok=True
                for s,(k,nx) in TX.items():
                    t=apply(sig,s)
                    if t not in TY: ok=False;break
                    k2,ny=TY[t]
                    if k!=k2 or (k=='S' and apply(sig,nx)!=ny) or (k=='HALT' and nx!=ny): ok=False;break
                if ok and len(TX)==len(TY): found=sig;break
            if found: break
        if found: break
    if found: break
out={'X':X[2:].replace('HHH','---'),'Y':Y[2:].replace('HHH','---'),'checked_states':len(TX),'renaming':None}
if found:
    mm,lm,rm,sw=found
    out['renaming']={'modes':mm,'L':lm,'R':rm,'swapLR':sw}
    ox,_=load(os.environ.get('OSWS_OUT','.')+f'/orbit/O_{X[2:]}.txt'); oy,_=load(os.environ.get('OSWS_OUT','.')+f'/orbit/O_{Y[2:]}.txt')
    posY={s:i for i,(_,s,_) in reversed(list(enumerate(oy)))}
    meet=None
    for i,(_,s,_) in enumerate(ox):
        t=apply(found,s)
        if t in posY: meet=(i,posY[t]); break
    out['orbits_meet']=meet
print(json.dumps(out))
