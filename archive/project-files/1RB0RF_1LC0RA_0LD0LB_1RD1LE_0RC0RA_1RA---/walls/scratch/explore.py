import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from loc import *
from gen_cycle import S, ltoks
from bbtools.symtm import tokens, Rep
from gen_wallcycle import strip_unroll
def strip_front(toks, word):
    toks=list(toks)
    for x in [int(c) for c in word]:
        while isinstance(toks[0],Rep):
            r=toks.pop(0); assert r.n.surely_ge(1), r
            toks.insert(0,Rep(r.word,r.n-1)); 
            for c in reversed(r.word): toks.insert(0,c)
        y=toks.pop(0); assert y==x,(y,x,toks[:5])
    return toks
P=int(sys.argv[1]); XO,YO,QO=(sys.argv[2:5] if len(sys.argv)>4 else ("20","20","20"))
# L1 input: out_R1 x-pair, out_R1 bad without top '01'
bad=f"0 0 1 0 {'1 0 '*P}(01)^Q+{QO}"
toks=tokens(f"0 0 1 0 (10)^x+{XO} (01)^y+{YO} "+bad)
seq=[('R1','L1','R2','A'),('R2','L2','R3','F'),('R3','L3','R4','A'),('R4','L4','R1','B')]*2
for (Rp,Lp,Nx,st) in seq:
    s='Y '+' '.join(S[Rp+Lp])+' '+ltoks(toks)+' B> 0 T'
    c,r=go(s)
    if not (r=='touch' and c.left and str(c.left[-1])=='Y' and len(c.left)==1):
        print(f'{Lp}: TURNS at the bad pair: state {"ABCDEF"[c.state]}, left',ltoks(c.left)[-160:],'| right',ltoks(c.right)[:80]); break
    rt=list(c.right); rt[0]=0
    rest=strip_front(rt[:-1] if str(rt[-1])=='T' else rt, '0'+(S[Lp+Nx] if Nx!='R1' else '00'))
    print(f'{Lp} out:',ltoks(rest))
    unit = ' 0 1 1' if Nx=='R1' else ''
    s=f'L{unit} {st}> '+ltoks(rest)+' '+' '.join(S[Lp+Nx] if Nx!='R1' else '00')+' T'
    c,r=go(s)
    if r!='touch' or 'ABCDEF'[c.state]!=st or str(c.right[0])!='T':
        print(f'{Nx}: odd end {r} {"ABCDEF"[c.state]}',ltoks(c.left)[-160:],'|',ltoks(c.right)[:60]); break
    left=c.left[1:]
    if Nx=='R1':
        left=strip_unroll(left,'011'); left=strip_unroll(left,'01')  # unit, then R1L1 shift
        print(f'{Nx} out (one cycle done):',ltoks(left)); toks=left; 
        seq2=True
    else:
        left=strip_unroll(left,S[Nx+'L'+Nx[1]])
        print(f'{Nx} out:',ltoks(left)); toks=left
