import sys
sys.path.insert(0, "/home/user/bbe/tools/py")
from bbtools.symtm import Config, run, step, Halted
from bbtools.machine import Machine
m=Machine.parse("1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA")
c=Config.parse(sys.argv[1]); seen=[]
def stop(x):
    if x.state in (0,5) : seen.append(str(x))
    return False
try: run(m,c,stop,max_moves=int(sys.argv[2]),rotate=True)
except Exception as e: print(type(e).__name__, e)
for s in seen[-int(sys.argv[3]):]: print(s)
print("final",c)
