import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M=symtm.Machine.parse('1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC')
a=sys.argv[1]; st=sys.argv[2]; maxn=int(sys.argv[3])
c=symtm.Config.parse(a); hits=[0]
def stop(c):
    if str(c.state)==st and not c.steps.is_zero():
        print(c.steps, c); hits[0]+=1
    return hits[0]>=maxn
try: symtm.run(M,c,stop,rotate=True)
except Exception as e: print('EXC',type(e).__name__,e)
