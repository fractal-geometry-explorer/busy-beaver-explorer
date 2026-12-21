import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'
X=['(110)^x+1','(110110)^x+1','110 (110110)^x']
N=['(110110)^n','110 (110110)^n']
for xi,xs in enumerate(X):
  for ni,ns in enumerate(N):
    a=f'L 1110 {xs} 0 {ns} 11 C> 0^inf'
    # simulate to find end: just try various ends? use prove without end? 
    try:
        txt,fin=symtm.prove(M,f'r_{xi}{ni}',a,None,rotate=True,count_first=True)
        print('OK',a,'->',fin)
    except Exception as e: print('FAIL',a,type(e).__name__,e)
