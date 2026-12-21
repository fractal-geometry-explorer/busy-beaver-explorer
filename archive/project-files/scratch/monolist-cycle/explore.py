import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M=symtm.Machine.parse('1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC')
def stop(c):
    return (not c.steps.is_zero()) and str(c.state)=='C' and c.right and isinstance(c.right[0],symtm.Blank)
for a in sys.argv[1:]:
    c=symtm.Config.parse(a)
    try:
        f=symtm.run(M,c.copy(),stop,rotate=True)
        print('OK ',a,'\n -> ',f,'\n')
    except Exception as e: print('FAIL',a,type(e).__name__,e,'\n')
