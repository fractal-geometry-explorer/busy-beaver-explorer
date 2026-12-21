import sys
sys.path.insert(0,'../parity-law/tokens')
import macro, sym
T=int(sys.argv[1])
cells=[0]*200; h=100
cells,h,kind,k=macro.run_to_next(cells,h,0)
tot=k; n=0; cfg=macro.from_tape(cells,h,kind)
from collections import Counter
kinds=Counter(); bad=0
while tot<T:
    cells,h,kind,k2=macro.run_to_next(cells,h,3 if cfg[0]=='D' else 2)
    true=macro.from_tape(cells,h,kind)
    pred,r=sym.step(cfg)
    kinds[r]+=1
    if pred!=true:
        bad+=1
        if bad<10: print('MISMATCH',r,cfg,'\n pred',pred,'\n true',true)
    cfg=true; tot+=k2; n+=1
print(n,bad,kinds)
