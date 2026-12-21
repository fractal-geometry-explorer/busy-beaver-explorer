import sys
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools import symtm as S
from bbtools.machine import Machine
m=Machine.parse(sys.argv[1]); c=S.Config.parse(sys.argv[2]); tr=[]
try: S.run(m,c,lambda c: False,max_moves=2000,trace=tr)
except Exception as e: pass
for x in tr: print(x[0], x[2])
