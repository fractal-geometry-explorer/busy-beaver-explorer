import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'
rules=[('conv_entry','L 1 0 1 1 0 0 (110110)^m 1 D> 0 1 0 0 0 1 (001001)^q+1 0001 R',
        'L 1 0 1 1 1 0 1 (101101)^m 1 0 1 1 0 1 1 0 0 (110110)^q 1 D> 0 1 0 0 0 1 R')]
for name,a,b in rules:
    try:
        txt,fin=symtm.prove(M,name,a,b,rotate=True,count_first=True); print('PROVED',name,fin.steps)
    except Exception as e: print('FAIL',name,str(e)[:300])
