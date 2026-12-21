import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, STATES, Blank
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
from front2 import pre, sig
r=int(sys.argv[1]); s=sys.argv[2]; N=int(sys.argv[3])
seen=[]
def stop(c):
    if STATES[c.state]=='C' and len(c.left)==1 and isinstance(c.left[0],Blank) and not c.steps.is_zero():
        seen.append(str(c)+'  @'+str(c.steps))
        return len(seen)>=N
    return False
c=Config.parse(pre[r]+" "+sig[s]); tr=[]
try: run(M,c,stop,max_moves=400000,trace=tr,rotate=True)
except TouchContext as e: print('touch',e,tr[-1][2] if tr else c)
except Exception as e: print('ERR',type(e).__name__,e)
for x in seen: print(x)
