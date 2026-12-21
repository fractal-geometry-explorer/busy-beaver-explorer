import sys
sys.path.insert(0,'/home/user/w2/b'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from loc import *
from gen_cycle import ltoks
from zx import is_anchor
s=sys.argv[1]
c=Config.parse(s)
cnt=[0]
def stopf(c):
    if c.state!=0: stopf.armed=True; return False
    return stopf.armed and is_anchor(c.left[1:])
stopf.armed=False
try:
    run(m,c,stopf,max_moves=10**7); print('stopped')
except TouchContext: print('touch')
print('ABCDEF'[c.state], ltoks(c.left), '|', ltoks(c.right)); print(c.steps)
