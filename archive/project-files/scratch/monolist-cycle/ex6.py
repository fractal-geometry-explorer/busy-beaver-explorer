import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M=symtm.Machine.parse('1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC')
c=symtm.Config.parse(sys.argv[1]); tr=[]
try: symtm.run(M,c,lambda c:False,rotate=True,trace=tr,max_moves=int(sys.argv[2]))
except Exception as e: print('EXC',type(e).__name__,e)
pat=sys.argv[3]
for x in tr:
    s=str(x[2])
    if pat in s: print(x[0], x[2].steps, s[:300])
