import sys
from loc import *
from bbtools.symtm import Rep
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from wall_birth import HRE
def conc(toks,v=30):
    t=''
    for x in toks:
        if isinstance(x,Rep): t+=''.join(map(str,x.word))*(x.n.k+sum(v*cv for cv in x.n.c.values()))
        elif isinstance(x,int): t+=str(x)
    return t
if __name__=='__main__':
    c=Config.parse(sys.argv[1])
    def stop(c):
        if c.state!=0: return False
        t=conc(c.left).lstrip('0')
        if not t.endswith('0100101'): return False
        mm=HRE.search(t); return bool(mm and mm.group(1))
    try:
        run(m,c,stop,max_moves=10**6); show(c,'H')
    except Exception as e: print('STOP',type(e).__name__,e); show(c,'x')
