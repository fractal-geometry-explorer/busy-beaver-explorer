import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
from bbtools.symtm import Config, run, TouchContext, NeedSplit, Halted
from bbtools.machine import Machine
M=Machine.parse('1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD')
s=sys.argv[1]; k=int(sys.argv[2])
c=Config.parse(s)
try:
    run(M,c,lambda c: len(c.left)<=k,max_moves=5000,rotate=True)
    print('STOP', c, ' steps', c.steps)
except Exception as e: print(type(e).__name__, c, c.steps)
