# generate packets W_k with round_check's predict (exact Round.v model); pickle list
import sys, pickle
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py')
sys.argv=['x','0','0']
src=open(sys.path[0]+'/round_check.py').read().split('real = int')[0]
exec(src)
from psim import first_restart
S=first_restart()
W=norm([list(t) for t in S.R[::-1]])[6:]
R=int(sys.argv_[1]) if False else 0
