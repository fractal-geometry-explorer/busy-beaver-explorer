import sys; sys.argv_save=list(sys.argv)
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from loc import *
from gen_cycle import S, ltoks
from bbtools.symtm import tokens, Rep
from gen_wallcycle import strip_unroll
exec(open('explore.py').read().split('P=int')[0])
XO,YO,QO=sys.argv[1:4]
def fmt(c): return ltoks(c.left)+' '+'ABCDEF'[c.state]+'> '+ltoks(c.right)
bad=f"0 0 1 0 1 0 1 0 (01)^Q+{QO}"
toks=tokens(f"0 0 1 0 (10)^x+{XO} (01)^y+{YO} "+bad)
seq=[('R1','L1','R2','A'),('R2','L2','R3','F'),('R3','L3','R4','A'),('R4','L4','R1','B')]
for (Rp,Lp,Nx,st) in seq:
    s='Y '+' '.join(S[Rp+Lp])+' '+ltoks(toks)+' B> 0 T'
    if Lp=='L4':
        s='L '+ltoks(toks)+' B> 0 0 0 (10)^z+10 0 1 0 1 0 T'
    c,r=go(s); print(f"('b{Lp.lower()}', '{s}',\n   '{fmt(c)}'),")
    if Lp=='L4': break
    rt=list(c.right); rt[0]=0
    rest=strip_front(rt[:-1] if str(rt[-1])=='T' else rt, '0'+S[Lp+Nx])
    s=f'L {st}> '+ltoks(rest)+' '+' '.join(S[Lp+Nx])+' T'
    c,r=go(s); print(f"('b{Nx.lower()}', '{s}',\n   '{fmt(c)}'),")
    left=c.left[1:]
    left=strip_unroll(left,S[Nx+'L'+Nx[1]])
    toks=left
