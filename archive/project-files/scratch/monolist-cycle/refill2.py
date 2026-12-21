import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'
rules=[
 ('r3_even','L 0 (110110)^m+1 11 C> 0^inf','L 0 (110110)^m+1 110 11 C> 0^inf'),
 ('r3_odd','L 0 110 (110110)^m+1 11 C> 0^inf','L 0 (110110)^m+2 11 C> 0^inf'),
]
for name,a,b in rules:
    try:
        txt,fin=symtm.prove(M,name,a,b,rotate=True,count_first=True)
        print('PROVED',name,fin); open('/home/user/w/'+name+'.lean','w').write(txt)
    except Exception as e: print('FAIL',name,e)
