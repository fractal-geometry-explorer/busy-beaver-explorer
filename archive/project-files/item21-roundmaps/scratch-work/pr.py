import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine
from bbtools import symtm
from ex import M3,M2
def tryprove(M,start,end,name='t',rotate=True,show=True):
    try:
        th=symtm.prove(M,name,start,end,rotate=rotate)
        if show: print('OK', name, ':', start,'->',end)
        return th
    except Exception as e:
        print('FAIL',name, type(e).__name__, str(e)[:300]); return None
if __name__=='__main__':
    th=tryprove(M3 if sys.argv[1]=='3' else M2, sys.argv[2], sys.argv[3])
    if th and len(sys.argv)>4: print(th)
