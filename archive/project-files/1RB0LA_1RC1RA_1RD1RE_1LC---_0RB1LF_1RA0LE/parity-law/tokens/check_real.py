from macro import *
import sys
# simulate real run from blank, collecting macro points, and compare macro step predictions
T=int(sys.argv[1])
cells=[0]*200; h=100; st=0
cells,h,kind,k=run_to_next(cells,h,st)
tot=k; n=0; bad=0
cfg=from_tape(cells,h,kind)
from collections import Counter
types=Counter()
while tot<T:
    nxt,k=step(cfg)
    if isinstance(nxt,str): print('stop',nxt,cfg); break
    # also compute true next by continuing real tape
    cells,h,kind,k2=run_to_next(cells,h,3 if cfg[0]=='D' else 2)
    true=from_tape(cells,h,kind)
    if true!=nxt:
        bad+=1
        if bad<5: print('MISMATCH',cfg,'\n  pred',nxt,'\n  true',true)
    types[(cfg[0],nxt[0])]+=1
    cfg=true; tot+=k2; n+=1
print('macro steps',n,'mismatch',bad,types)
