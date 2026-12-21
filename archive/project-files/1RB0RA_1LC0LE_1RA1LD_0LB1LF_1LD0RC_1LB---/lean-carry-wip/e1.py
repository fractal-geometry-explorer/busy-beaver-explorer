import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, STATES, Blank
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
def go(s, N=6, mm=400000):
    c=Config.parse(s); tr=[]; seen=[]
    def stop(c):
        if STATES[c.state] in 'D' and len(c.left)==1 and isinstance(c.left[0],Blank) and not c.steps.is_zero():
            seen.append(str(c)+'  @'+str(c.steps)); return len(seen)>=N
        return False
    try:
        f=run(M,c,stop,max_moves=mm,trace=tr,rotate=True); res='STOP'
    except TouchContext as e: res='TOUCH '+str(e)+' '+str(tr[-1][2] if tr else c)+' @'+str((tr[-1][2] if tr else c).steps)
    except Exception as e: res='ERR '+type(e).__name__+' '+str(e)
    for x in seen: print('  ',x)
    print(res)
if __name__=='__main__':
    p=sys.argv[1]
    go(f"0^inf C> 0 1 0 1 1 1 1 1 1 1 0 0 (100)^{p} (110)^2 1 1 1 1 0 (110)^3 1 1 (100)^X+2 T", int(sys.argv[2]))
