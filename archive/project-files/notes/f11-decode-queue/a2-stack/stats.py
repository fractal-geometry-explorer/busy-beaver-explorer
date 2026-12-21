import sys, collections
from gstep import *
N=int(float(sys.argv[1]))
cfg=START; cL=collections.Counter(); cR=collections.Counter(); heads=collections.Counter()
maxlen=0
for i in range(N):
    mode,gL,GR=cfg
    if i%1000==0:
        for x in gL: cL[(min(x[0],9),x[1])]+=1
        for x in GR: cR[(min(x[0],9),x[1])]+=1
    heads[(mode, gL[0] if gL else None, gL[1] if len(gL)>1 else None, GR[0] if GR else None)]+=1
    cfg=gstep(*cfg)
    if cfg is None: print('NONE at',i); break
print('len',len(cfg[1]),len(cfg[2]))
print('L items',sorted(cL.items()))
print('R items',sorted(cR.items()))
print('distinct head contexts',len(heads))
