import re,sys
sys.path.insert(0,'/home/user/w2/b'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py'); sys.path.insert(0,'/home/user/bbe/tools/py')
from loc import *
from gen_cycle import ltoks
from zx import is_anchor
R0s=sys.argv[1]
st='t 0 1 0 0 1 0 1 A> '+R0s
c=Config.parse(st)
try: run(m,c,lambda c: False,max_moves=10**7); print('no touch')
except TouchContext: print('touch')
r=list(c.right); r[0]=0; R1=ltoks(r); print('B?','ABCDEF'[c.state], R1, c.steps)
assert R1.startswith('0 0 0 1 0 1 0 1 ')
R1=R1[len('0 0 0 1 0 1 0 1 '):]
st3='t 0 1 0 0 1 0 1 0 F> '+R1
c=Config.parse(st3)
def stopf(c):
    if c.state!=0: stopf.armed=True; return False
    return stopf.armed and is_anchor(c.left[1:])
stopf.armed=False
try: run(m,c,stopf,max_moves=10**7); print('stopped')
except TouchContext: print('touch')
print('ABCDEF'[c.state], ltoks(c.left), '|', ltoks(c.right)); print(c.steps)
