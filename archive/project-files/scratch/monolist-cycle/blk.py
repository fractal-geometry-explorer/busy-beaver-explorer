import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'
for name,a,b in [(sys.argv[1],sys.argv[2],sys.argv[3])]:
    try:
        txt,fin=symtm.prove(M,name,a,b,rotate=True,count_first=True); print('PROVED',name,fin.steps); open(name+'.lean','w').write(txt)
    except Exception as e: print('FAIL',name,str(e)[:300])
