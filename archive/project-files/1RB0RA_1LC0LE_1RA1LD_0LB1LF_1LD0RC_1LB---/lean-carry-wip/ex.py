import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, NeedSplit, Halted
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
def explore(s,maxm=200000,stop=None):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,stop or (lambda c:False),max_moves=maxm,trace=tr,rotate=True)
        return 'stop', tr[-1][2] if tr else c
    except Exception as e:
        last=tr[-1][2] if tr else c
        return type(e).__name__+':'+str(e)[:80], last
if __name__=='__main__':
    for s in sys.argv[1:]:
        r,c=explore(s); print(r); print('  ',c, 'steps',c.steps)
