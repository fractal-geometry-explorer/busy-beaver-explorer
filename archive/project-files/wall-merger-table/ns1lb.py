import sys; sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---/py')
from merger_table import *
m=Machine.parse('1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---')
for a,p,q,r in [('1001','1001','10010','1001')]:
  for H in ['s8','s20','s40']:
    s=(f"0^inf D> {'1000 '*30}(1000)^x {a} {blk('s16','v')}{p} {q} {blk(H,'y')}{r} 1000 1000 1000 1000 1000 1000 (1000)^z 1001 1000 1000 1000 1000 1000 1000 (1000)^u R")
    res=sweeps(m,symtm.Config.parse(s),400); print(H,res[0],res[1],res[2][-300:])
