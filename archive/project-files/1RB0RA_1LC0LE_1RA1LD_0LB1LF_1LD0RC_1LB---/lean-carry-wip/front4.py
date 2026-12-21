import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, STATES, Blank
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
s="0^inf C> 0 1 0 (110)^p 1 1 1 1 (110)^x+2 1 1 1 0 0 1 0 0 1 0 0 (110)^z+8 1 1 (110)^u+2 1 1 1 0 0 (100)^w+2 R"
seen=[]
def stop(c):
    if STATES[c.state] in 'CD' and len(c.left)==1 and isinstance(c.left[0],Blank) and not c.steps.is_zero():
        seen.append(str(c)+'  @'+str(c.steps)); return len(seen)>=int(sys.argv[1])
    return False
c=Config.parse(s); tr=[]
try: run(M,c,stop,max_moves=400000,trace=tr,rotate=True)
except Exception as e: print('ERR',type(e).__name__,e)
for x in seen: print(x)
