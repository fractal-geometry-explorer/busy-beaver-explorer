import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, STATES
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
def ex(s):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,lambda c:False,max_moves=200000,trace=tr,rotate=True)
    except TouchContext as e:
        last=tr[-1][2] if tr else c
        return str(e), last
for r in (0,1,2):
    s=f"0^inf C> 0 1 0 (110)^p 1 1 1 1 (110)^x+2 1 1 1 0 0 {'1 0 0 '*r}R"
    e,c=ex(s); print(r, e, c, c.steps)
