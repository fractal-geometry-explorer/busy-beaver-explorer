import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from loc import *
from gen_cycle import S, ltoks
from gen_wallcycle import strip_unroll
def fmt(c): return ltoks(c.left)+' '+'ABCDEF'[c.state]+'> '+ltoks(c.right)
s=sys.argv[1]
for k in range(int(sys.argv[2])):
    c,r=go(s); print(s,'\n  ->',fmt(c),r)
    if 'ABCDEF'[c.state]=='F': left=strip_unroll(c.left[1:],S['R3L3']); s='L '+ltoks(left)+' B> 0 0 0 1 0 1 0 T'
    elif 'ABCDEF'[c.state]=='A': left=strip_unroll(c.left[1:],S['R2L2']); s='L '+ltoks(left)+' B> 0 0 0 1 0 1 0 1 T'
    else: break
