import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M=symtm.Machine.parse('1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC')
def stop(c):
    return (not c.steps.is_zero()) and str(c.state)=='C' and c.right and isinstance(c.right[0],symtm.Blank)
a=sys.argv[1]
c=symtm.Config.parse(a); tr=[]
try:
    f=symtm.run(M,c.copy(),stop,rotate=True,trace=tr); print('OK',f)
except Exception as e: print('FAIL',type(e).__name__,e)
for x in tr[-int(sys.argv[2]):]: print(x[0],x[2])
