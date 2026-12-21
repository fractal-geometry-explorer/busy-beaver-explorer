import time,sys
from bacc2 import *
for tgt in [1e7,3e7,1e8]:
    t0=time.time(); res=run(int(tgt)); print(int(tgt), res[5], len(res[2].r)+len(res[3].r), round(time.time()-t0,1))
