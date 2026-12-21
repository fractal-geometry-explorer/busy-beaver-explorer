import sys
sys.path.insert(0,'../parity-law/tokens')
import macro, sym
import numpy as np
from collections import defaultdict
T=int(sys.argv[1])
cells=[0]*200; h=100
cells,h,kind,k=macro.run_to_next(cells,h,0)
tot=k; cfg=macro.from_tape(cells,h,kind)
S=defaultdict(list)
while tot<T:
    cells,h,kind,k2=macro.run_to_next(cells,h,3 if cfg[0]=='D' else 2)
    true=macro.from_tape(cells,h,kind)
    pred,r=sym.step(cfg)
    typ,L,c,g,R=cfg
    b2=L[-1] if L else 0; b3=L[-2] if len(L)>1 else 0
    k,z=(R[0] if R else (0,0)); z=z or 0
    S[r].append(([1,c,g or 0,b2,b3,k,z, (1 if g is None else 0)],k2))
    cfg=true; tot+=k2
for r,v in S.items():
    X=np.array([a for a,_ in v],float); y=np.array([b for _,b in v],float)
    co,res,rk,sv=np.linalg.lstsq(X,y,rcond=None)
    err=np.abs(X@co-y).max()
    print(r,len(v),np.round(co,3),'maxerr',err)
