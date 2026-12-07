"""Generate the one-block lemmas of lean/RoundLaw.lean (the round law); paste the output above the induction."""
import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../tools/py'))
from bbtools.machine import Machine
from bbtools import symtm
from bbtools.symtm import Config, STATES, Ctx
M="1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE"
def P(name,start,end,doc):
    th,_=symtm.prove(M,name,Config.parse(start),Config.parse(end),doc=doc,rotate=True)
    print(th)
P('fwd_one_raw',"L C> 1 1 (11)^j 0 R","L 1 (10)^j 1 1 C> R","fwd")
P('ret_zero_raw',"L 1 1 1 E> 1 R","L E> 1 1 1 0 R","ret0")
P('ret_succ_raw',"L 1 (10)^j 1 0 1 1 E> 1 R","L E> 1 1 0 (10)^j 1 1 0 R","retS")
P('stop_one_raw',"L C> 1 0 R","L E> 1 1 R","stop1")
P('stop_odd_raw',"L C> 1 1 1 (11)^k 0 R","L E> 1 1 0 (10)^k 1 R","stopodd")
