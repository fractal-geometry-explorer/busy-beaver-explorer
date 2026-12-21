import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'
rules=[
 ('refill_even','L 0 0 (110110)^m 11 C> 0^inf','L 0 0 (110110)^m 110 11 C> 0^inf'),
 ('refill_odd','L 0 1 1 0 0 110 (110110)^m 11 C> 0^inf','L 0 1 1 1 0 (110110)^m+1 11 C> 0^inf'),
 ('refill_fix','L 0 1 110 (110110)^m 11 C> 0^inf','L 0 0 (110110)^m+1 11 C> 0^inf'),
 ('refill3','L 110 110 0 (110110)^m 11 C> 0^inf','L 110 0 (110110)^m+2 11 C> 0^inf'),
]
for name,a,b in rules:
    try:
        txt,fin=symtm.prove(M,name,a,b,rotate=True,count_first=True)
        print('PROVED',name,fin.steps); open('/home/user/w/'+name+'.lean','w').write(txt)
    except Exception as e: print('FAIL',name,e)
