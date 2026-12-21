import sys, os
os.environ.setdefault('ZMAX','4'); os.environ.setdefault('ETAIL','1'); os.environ['ABS']='1'
sys.path.insert(0,'/mnt/project-files/counter-of-counters-89727/front')
import explore7 as X
from explore2 import Rep, Config, Ctx, m
from bbtools.symtm import Lin, run as srun
win = (0,1,0,1,0,1,0,1,0,1, Rep((0,1,0,1,0,1), Lin('v')+1), 0)
left, st = X.left_items2(('SW', 0, win, False))
c = Config(left, st, [0, Ctx('R')])
tr=[]
try: srun(m, c, X.stop3, max_moves=20000, rotate=True, trace=tr)
except Exception as e: print('EXC', type(e).__name__, e)
for ev in tr[-25:]: print(ev[0], ev[2])
print('final', c)
print('try_sw', X.try_sw(c))
