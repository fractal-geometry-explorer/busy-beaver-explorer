import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'
rules=[
 ('a','L 0 (110110)^m 11 C> 0^inf','L 0 (110110)^m 110 11 C> 0^inf'),
 ('b','L 0 0 (110110)^m 11 C> 0^inf','L 0 0 (110110)^m 110 11 C> 0^inf'),
 ('c','L 0 110 (110110)^m 11 C> 0^inf','L 1 (110110)^m+1 11 C> 0^inf'),
 ('d','L 0 0 110 (110110)^m 11 C> 0^inf','L 1 0 (110110)^m+1 11 C> 0^inf'),
 ('e','L 1 110 (110110)^m 11 C> 0^inf','L 0 (110110)^m+1 11 C> 0^inf'),
 ('f','L 1 1 0 110 (110110)^m 11 C> 0^inf','L 1 0 110 (110110)^m 110 11 C> 0^inf'),
]
for name,a,b in rules:
    try:
        txt,fin=symtm.prove(M,name,a,b,rotate=True,count_first=True)
        print('PROVED',name,a,'=>',b,fin.steps)
    except Exception as e: print('FAIL',name,str(e)[:150])
