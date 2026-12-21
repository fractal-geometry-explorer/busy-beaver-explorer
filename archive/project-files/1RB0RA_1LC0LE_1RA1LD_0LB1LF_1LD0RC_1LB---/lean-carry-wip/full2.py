import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, Blank, canon
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
def go(s, N=6):
    c=Config.parse(s); arr=[]
    def stop(c):
        if c.state==2 and len(c.left)==1 and isinstance(c.left[0],Blank):
            arr.append(' '.join(map(str,canon(c.right)))+'  @'+str(c.steps))
            return len(arr)>N
        return False
    try:
        run(M,c,stop,max_moves=2000000,rotate=True)
    except Exception as e:
        arr.append(type(e).__name__+' '+str(e)[:60]+' '+str(c))
    for a in arr: print(a)
for s in sys.argv[1:]: go(s)
