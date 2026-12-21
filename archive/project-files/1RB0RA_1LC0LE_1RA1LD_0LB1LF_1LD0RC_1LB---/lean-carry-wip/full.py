import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, Blank, canon
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
def go(s, n=1):
    c=Config.parse(s); cnt=[0]
    def stop(c):
        if c.state==2 and len(c.left)==1 and isinstance(c.left[0],Blank):
            cnt[0]+=1
            return cnt[0]>n
        return False
    tr=[]
    try:
        run(M,c,stop,max_moves=500000,trace=tr,rotate=True)
        print('OK', ' '.join(map(str,canon(c.right))), c.steps)
    except Exception as e:
        print(type(e).__name__, str(e)[:60]); print('  ', tr[-1][2] if tr else c)
for s in sys.argv[1:]: go(s)
