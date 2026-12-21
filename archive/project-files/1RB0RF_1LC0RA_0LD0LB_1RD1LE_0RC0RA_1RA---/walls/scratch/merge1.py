import sys,os
sys.path.insert(0,'/home/user/bbe/tools/py'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from bbtools.symtm import Config, run, TouchContext, canon
from gen_cycle import m, S
for P in (0,1):
    s=f"W 0 0 1 0 (10)^x+5 (01)^y+5 0 0 1 0 (10)^{P} (01)^q+5 B> 0 T"
    c=Config.parse(s)
    try: run(m,c,lambda c: False, max_moves=10**6)
    except TouchContext: pass
    print(P,c.steps,'ABCDEF'[c.state],' '.join(map(str,canon(c.left))),'|',c.right)
print(S)
