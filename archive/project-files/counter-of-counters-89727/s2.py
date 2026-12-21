import sys; sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine
from bbtools.symtm import *
m=Machine.parse('1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA')
D={'a':'01011111111111','b':'010111','c':'01010111111111','d':'01010101111111','w':'0101111111','W':'01011111','f':'0101010111111111'}
def go(s,maxm=3000,show=False):
    c=Config.parse(s); tr=[]
    try:
        run(m,c,lambda c:False,max_moves=maxm,trace=tr)
    except Exception as e: r=type(e).__name__+' '+str(e)
    if show:
        for ev in tr:
            if ev[0]=='cross': print('  CROSS',ev[1],'==>',ev[2])
    return r, c
for x in sys.argv[1:]:
    r,c=go(x,show=True); print(x,'::',r,'::',c,c.steps)
