import sys
sys.path.insert(0, "/home/user/bbe/tools/py")
from bbtools.symtm import Config, run, NeedSplit
from bbtools.machine import Machine
m=Machine.parse("1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA")
c=Config.parse(sys.argv[1]); tr=[]
try: run(m,c,lambda x: False,max_moves=int(sys.argv[2]) if len(sys.argv)>2 else 3000,trace=tr,rotate=True)
except Exception as e: print(type(e).__name__, e)
print(c)
for t in tr[-15:]: print(t)
