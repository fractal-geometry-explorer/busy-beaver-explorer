import sys
sys.path.insert(0,'/home/user/bbe/tools/py'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from bbtools.symtm import Config, run, TouchContext, canon
from gen_cycle import m, S
# R2 pass input pair (x,y) then defect D(P) then T, preceded by left L
for P in (0,1):
    D = '0 0 1 0 0 1' if P==0 else '0 0 1 0 1 0 0 1'
    s=f"L A> (10)^x+5 1 0 0 1 (01)^y+5 {D} (01)^q+5 0 0 1 0 1 0 T"
    c=Config.parse(s)
    try: run(m,c,lambda c: False, max_moves=10**6)
    except TouchContext as e: print('touch')
    print(P,c.steps,'ABCDEF'[c.state],' '.join(map(str,canon(c.left))),'|',' '.join(map(str,c.right)))
