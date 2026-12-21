import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'
rules=[
 ('refill_1','L 1110 (110)^x+1 0 (110)^n+1 11 C> 0^inf','L 1110 (110)^x 1110 (110)^n+2 11 C> 0^inf'),
 ('refill_2','L 110 1110 (110)^n+1 11 C> 0^inf','L 110 0 (110)^n+3 11 C> 0^inf'),
 ('refill_3','L 0 (110)^n+1 11 C> 0^inf','L 0 (110)^n+2 11 C> 0^inf'),
]
for name,a,b in rules:
    try:
        txt,fin=symtm.prove(M,name,a,b,rotate=True,count_first=True)
        print('PROVED',name,fin); open('/home/user/w/'+name+'.lean','w').write(txt)
    except Exception as e: print('FAIL',name,e)
