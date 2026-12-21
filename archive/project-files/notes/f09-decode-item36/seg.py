import sys
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools import symtm as S
from bbtools.machine import Machine
m=Machine.parse(sys.argv[1])
for cs in sys.argv[2:]:
    c=S.Config.parse(cs); tr=[]
    try:
        S.run(m,c,lambda c: False,max_moves=2000,trace=tr)
    except Exception as e:
        print(cs,' ==> ',type(e).__name__, c, c.steps)
