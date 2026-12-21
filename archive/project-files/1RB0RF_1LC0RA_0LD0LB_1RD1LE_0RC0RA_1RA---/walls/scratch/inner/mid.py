import sys
sys.path.insert(0,'/home/user/w2/b'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py'); sys.path.insert(0,'/home/user/bbe/tools/py')
from loc import *
from gen_cycle import ltoks, S
from zx import is_anchor
def go(st, anchor=False):
    c=Config.parse(st)
    def stopf(c):
        if not anchor: return False
        if c.state!=0: stopf.armed=True; return False
        return stopf.armed and is_anchor(c.left[1:])
    stopf.armed=False
    try: run(m,c,stopf,max_moves=10**7); r='stop'
    except TouchContext: r='touch'
    return r,'ABCDEF'[c.state],ltoks(c.left),ltoks(c.right),c.steps
