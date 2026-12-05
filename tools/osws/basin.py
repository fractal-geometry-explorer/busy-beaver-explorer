#!/usr/bin/env python3
"""Basin screen: every valid state with at most maxLen elements per stack and counts <= maxC;
run K reduced steps; report how many halt and the halting door shapes."""
import os, sys, itertools, json, collections
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import svc
mdir=sys.argv[1]; maxLen=int(sys.argv[2]); maxC=int(sys.argv[3]); K=int(sys.argv[4])
modes,tl,tr=svc.toks(mdir)
def lists(ts):
    el=[(t,c) for t in ts for c in range(maxC+1)]
    for n in range(maxLen+1):
        yield from itertools.product(el, repeat=n)
cands=[(m,L,R) for m in modes for L in lists(tl) for R in lists(tr)]
# validity filter (K=0)
v=svc.run(mdir,cands,k=0,onlyvalid=True)
valid=[s for s,r in zip(cands,v) if r[0]]
res=svc.run(mdir,valid,k=K)
halts=[(s,r[2]) for s,r in zip(valid,res) if r[1]=='HALT']
doors=collections.Counter()
imm=[s for s,i in halts if i==0]
out={'machine':mdir[2:].replace('HHH','---'),'maxLen':maxLen,'maxC':maxC,'K':K,'candidates':len(cands),'valid':len(valid),
     'halting':len(halts),'halting_immediately':len(imm),'halt_step_hist':dict(collections.Counter(min(i,50) for _,i in halts)),
     'door_examples':[svc.fmt(s) for s in imm[:8]],'deep_halt_examples':[(svc.fmt(s),i) for s,i in sorted(halts,key=lambda x:-x[1])[:5]]}
print(json.dumps(out))
