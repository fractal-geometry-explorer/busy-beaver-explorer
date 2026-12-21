import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, NeedSplit, prove
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
def explore(s,maxm=20000):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,lambda c:False,max_moves=maxm,trace=tr,rotate=True)
    except Exception as e:
        last=tr[-1][2] if tr else c
        return type(e).__name__, str(e)[:80], last
    return 'none',None,c
if __name__=='__main__':
    for s in sys.argv[1:]: print(s,'=>',explore(s))
