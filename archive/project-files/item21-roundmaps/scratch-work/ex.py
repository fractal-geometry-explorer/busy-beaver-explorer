import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine
from bbtools import symtm
from bbtools.symtm import Config
M3="1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
M2="1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
def explore(M, s, maxmoves=2000, show=0, rotate=True):
    m=Machine.parse(M); c=Config.parse(s); hist=[]
    try:
        for i in range(maxmoves):
            hist.append(repr(c))
            try: symtm.run(m,c,lambda c:False,max_moves=1,rotate=rotate)
            except RuntimeError: pass
    except Exception as e:
        print('STOP', type(e).__name__, e)
    for h in hist[-show:] if show else []: print('  ',h)
    print('END', c, 'steps', c.steps)
    return c
if __name__=='__main__':
    explore(M3 if sys.argv[1]=='3' else M2, sys.argv[2], int(sys.argv[3]) if len(sys.argv)>3 else 2000, int(sys.argv[4]) if len(sys.argv)>4 else 0)
