import sys
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools import seqtm, symtm
from bbtools.machine import Machine
m=Machine.parse(sys.argv[1]); cfg=seqtm.parse(sys.argv[2]); N=int(sys.argv[3])
for t in range(N):
    first=[True]
    def stop(c):
        if first[0]: first[0]=False; return False
        return len(c.left)==1 and isinstance(c.left[0],symtm.Blank)
    parts=[]
    try:
        cfg=seqtm.run(m,cfg,stop,max_moves=5000,parts=parts)
    except Exception as e:
        print('FAIL',t,type(e).__name__,str(e)[:300])
        for p in parts[-3:]: print('   ', p[1] if isinstance(p,tuple) else p.after)
        break
    cfg.steps=symtm.lin(0)
