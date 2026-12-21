import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, canon, STATES
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
def rev(s,maxm=400000):
    c=Config.parse(s); tr=[]
    try: run(M,c,lambda c:False,max_moves=maxm,trace=tr,rotate=True)
    except Exception as e: print('END',type(e).__name__,str(e)[:60])
    lastdir=None
    for t in tr:
        if t[0]=='step':
            b,a=t[1],t[2]
            d='R' if len(a.left)>len(b.left) else 'L'
        elif t[0]=='cross': d=t[3].d.upper()
        else: continue
        if d!=lastdir:
            print(d, ' '.join(map(str,canon(t[1].left))),STATES[t[1].state]+'>',' '.join(map(str,canon(t[1].right))))
            lastdir=d
    print('FINAL',tr[-1][2], tr[-1][2].steps)
rev(sys.argv[1])
