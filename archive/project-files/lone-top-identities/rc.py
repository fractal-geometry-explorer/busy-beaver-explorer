# import round_check.py's exact Round.v model (derive/predict) without running it
import sys
P='/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py'
sys.path.insert(0,P)
exec(open(P+'/round_check.py').read().split('real = int')[0])
from psim import first_restart
def W1():
    S=first_restart(); return norm([list(t) for t in S.R[::-1]])[6:]
def rounds(K):
    W=W1(); out=[W]
    for k in range(K): W,_=predict(W); out.append(W)
    return out
