import sys
sys.path.insert(0,'/home/user/bbe/tools/py'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from bbtools.symtm import prove
from gen_cycle import m
st='Y (01)^x+3 0 0 1 1 0 0 1 0 (01)^b+10 0 0 1 0 1 A> (10)^c+10 1 0^inf'
en='Y (01)^x+3 0 1 1 0 0 1 0 1 0 1 0 1 0 (10)^b+7 0 1 0 1 0 1 0 1 0 1 (01)^c+6 0 0 1 0 1 A> 1 0 1 0 1 0 1 0 1 0 1 0 1 0^inf'
r=prove(m,'merge_edge_gen',st,en,max_seg=int(sys.argv[1]),count_first=True)
open('/home/user/w5/merge_gen.lean','w').write(r[0]); print(len(r[0]), r[1:] if len(r)>1 else '')
