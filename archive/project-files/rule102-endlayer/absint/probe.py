import sys, pickle, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES
from endlayer import END, fmt, parse
M = FastModel(MACHINES[0])
for s in sys.argv[1:]:
    t = parse(s); g=M.G(t)
    print(s,' -> ',fmt(g) if not isinstance(g,str) else g)
