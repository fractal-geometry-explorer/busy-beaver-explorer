import sys
sys.path.insert(0, "/home/user/bbe/tools/py")
from bbtools.symtm import Config, run
from bbtools.machine import Machine
m=Machine.parse("1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA")
c=Config.parse(sys.argv[1]); tr=[]
try: run(m,c,lambda x:False,max_moves=int(sys.argv[2]),rotate=True,trace=tr)
except Exception as e: print(type(e).__name__, e)
for t in tr[-int(sys.argv[3]):]: print(t[0], t[2] if len(t)>2 else '')
print("final",c)
