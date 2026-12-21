import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine
from bbtools import symtm
from bbtools.symtm import Config, Ctx
from ex import M3, M2
def runto(M, s, state, leftlen, maxm=20000):
    m=Machine.parse(M); c=Config.parse(s); first=True
    def stop(c):
        nonlocal first
        if first: first=False; return False
        return 'ABCDEF'[c.state]==state and len(c.left)==leftlen and isinstance(c.left[0],Ctx)
    c=symtm.run(m,c,stop,max_moves=maxm,rotate=True)
    return c
if __name__=='__main__':
    c=runto(M3 if sys.argv[1]=='3' else M2, sys.argv[2], sys.argv[3], int(sys.argv[4]))
    print(c, 'steps', c.steps)
