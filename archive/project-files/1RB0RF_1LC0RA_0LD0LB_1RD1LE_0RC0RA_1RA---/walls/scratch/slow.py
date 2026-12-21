import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from loc import *
from gen_cycle import S, ltoks
from bbtools.symtm import tokens, Rep
from gen_wallcycle import strip_unroll
exec(open('explore.py').read().split('P=int')[0])
P=int(sys.argv[1]); XO,YO,QO=sys.argv[2:5]
def fmt(c):
    r=list(c.right)
    if c.left and str(c.left[-1]) in ('Y',) and len(c.left)==1: r[0]=0
    return ltoks(c.left)+' '+'ABCDEF'[c.state]+'> '+ltoks(r)
bad=f"0 0 1 0 {'1 0 '*P}(01)^Q+{QO}"
toks=tokens(f"0 0 1 0 (10)^x+{XO} (01)^y+{YO} "+bad)
print('R1 form: neighbour (x+%s, y+%s) bad (%d, Q+%d)'%(XO,YO,P,int(QO)+1))
seq=[('R1','L1','R2','A'),('R2','L2','R3','F'),('R3','L3','R4','A'),('R4','L4','R1','B')]
for (Rp,Lp,Nx,st) in seq:
    s='Y '+' '.join(S[Rp+Lp])+' '+ltoks(toks)+' B> 0 T'
    c,r=go(s); print(f"('{Lp}', '{s}',\n   '{fmt(c)}'),")
    rt=list(c.right); rt[0]=0
    w='0'+(S[Lp+Nx] if Nx!='R1' else '00')
    rest=strip_front(rt[:-1] if str(rt[-1])=='T' else rt, w)
    if Nx=='R1':
        print('X4:',ltoks(rest)); break
    s=f'L {st}> '+ltoks(rest)+' '+' '.join(S[Lp+Nx])+' T'
    c,r=go(s); print(f"('{Nx}', '{s}',\n   '{fmt(c)}'),")
    left=c.left[1:]
    left=strip_unroll(left,S[Nx+'L'+Nx[1]])
    toks=left
