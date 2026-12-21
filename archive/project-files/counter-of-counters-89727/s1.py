import sys; sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine
from bbtools.symtm import *
m=Machine.parse('1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA')
c=Config.parse(sys.argv[1])
tr=[]
try:
    run(m,c,lambda c:False,max_moves=int(sys.argv[2]) if len(sys.argv)>2 else 2000,trace=tr)
except Exception as e: print(type(e).__name__, e)
for ev in tr:
    if ev[0]=='cross': print('CROSS',ev[1],'==>',ev[2])
print(c, c.steps)
