import sys
sys.path.insert(0,'/home/user/bbe/tools/py'); sys.path.insert(0,'/home/user/f09')
from bbtools import seqtm, symtm
from bbtools.machine import Machine
from canonblk import canon_cfg
m=Machine.parse(sys.argv[1]); cfg=seqtm.parse(sys.argv[2]); N=int(sys.argv[3])
for t in range(N):
    first=[True]
    def stop(c):
        if first[0]: first[0]=False; return False
        return len(c.left)==1 and isinstance(c.left[0],symtm.Blank)
    try:
        cfg=seqtm.run(m,cfg,stop,max_moves=5000); st=cfg.steps; cfg=canon_cfg(cfg); print(t,cfg,'| steps',st)
    except Exception as e: print('FAIL',t,type(e).__name__,str(e)[:300]); break
    cfg.steps=symtm.lin(0)
