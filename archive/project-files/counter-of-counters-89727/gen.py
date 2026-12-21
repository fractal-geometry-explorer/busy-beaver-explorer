import sys; sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
import bbtools.symtm as S
S.MAX_CARRY=10
from bbtools.symtm import *
from bbtools.machine import Machine
M='1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
m=Machine.parse(M)
_orig_run=S.run
def prove_stop(name, start, stop, doc=None, max_seg=None):
    """like symtm.prove but stops at the first config with stop(cfg) (checked before each move)."""
    endcfg=[None]
    class Found(Exception): pass
    start=Config.parse(start)
    trace=[]
    c=start.copy()
    S.run(m, c, lambda c: (not c.steps.is_zero()) and stop(c), max_moves=100000, trace=trace, rotate=True)
    # reuse prove() with end = c  (same_config holds at c)
    txt,fin=S.prove(m, name, start, c, doc=doc, rotate=True, max_seg=max_seg)
    return txt,fin
def at_iface(state, leftlen=1, rprefix=None, rlen=None):
    def f(c):
        if c.state!=state or len(c.left)!=leftlen: return False
        if rlen is not None and len(c.right)!=rlen: return False
        if rprefix is not None:
            r=c.right
            return len(r)>=len(rprefix) and all(isinstance(x,int) for x in r[:len(rprefix)]) and r[:len(rprefix)]==rprefix
        return True
    return f
