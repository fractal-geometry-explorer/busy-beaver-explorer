import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, STATES, Blank
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
pre={0:"0^inf 1 (001)^p 0 0 1 0 0 0 1 0 (010)^x+1 0 1 0 0 1 0",
     1:"0^inf 1 (001)^p 0 0 1 1 0 0 1 0 (010)^x+1 0 1 0 0 1 0 0 1 0",
     2:"0^inf 1 0 (010)^p 0 1 0 0 0 0 0 0 1 0 (010)^x+1 0 1 0 0 1 0 0 1 0 0 1 0"}
sig={'C':"C> 1 F", 'Bv':"B> 1 0 (100)^n+1 F", 'Bz':"B> 0 0 (100)^n+6 F"}
def stop(c):
    return STATES[c.state]=='C' and len(c.left)==1 and isinstance(c.left[0],Blank) and not c.steps.is_zero() and c.right[:3]==[0,1,0]
if __name__=="__main__":
 for r in (0,1,2):
  for s,t in sig.items():
    c=Config.parse(pre[r]+" "+t); tr=[]
    try:
        f=run(M,c,stop,max_moves=200000,trace=tr,rotate=True); print(r,s,'STOP',f,f.steps)
    except TouchContext as e:
        last=tr[-1][2] if tr else c; print(r,s,'touch',e,last)
    except Exception as e: print(r,s,'ERR',type(e).__name__,e)
