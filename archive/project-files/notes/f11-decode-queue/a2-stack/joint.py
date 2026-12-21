import sys, collections
from gstep import *
N=int(float(sys.argv[1])); kl=int(sys.argv[2]); kr=int(sys.argv[3])
cfg=START; c=collections.Counter()
for i in range(N):
    mode,gL,GR=cfg
    c[(mode,tuple(gL[:kl]),tuple(GR[:kr]))]+=1
    cfg=gstep(*cfg)
print(len(c))
for k,v in sorted(c.items(),key=lambda kv:-kv[1]): print(v,k)
