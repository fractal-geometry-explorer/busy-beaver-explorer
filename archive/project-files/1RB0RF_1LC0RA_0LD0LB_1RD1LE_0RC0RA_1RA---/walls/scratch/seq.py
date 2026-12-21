import sys,re
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from loc import *
from bbtools.symtm import tokens, Rep
from gen_cycle import S, strip_lits, ltoks
from gen_wallcycle import strip_unroll
from wall_birth import HRE
ORDER=[('L3','R4','A'),('L4','R1','B'),('L1','R2','A'),('L2','R3','F')]
def conc(toks,v=30):
    t=''
    for x in toks:
        if isinstance(x,Rep): t+=''.join(map(str,x.word))*(x.n.k+sum(v*cv for cv in x.n.c.values()))
        elif isinstance(x,int): t+=str(x)
    return t
K=tokens(sys.argv[1]); i=int(sys.argv[2]); n=int(sys.argv[3])
for it in range(n):
    Lp,Nx,st=ORDER[i%4]; i+=1
    s=ltoks(K)+' B> 0 '+' '.join(S[Lp+Nx])+' T'
    c,r=go(s)
    print(f'turn {Lp}->{Nx}: {r} steps {c.steps} state {"ABCDEF"[c.state]} (want {st})')
    if r!='touch' or 'ABCDEF'[c.state]!=st: print('  L:',ltoks(c.left)); break
    w='011' if Nx=='R1' else S[Nx+'L'+Nx[1]]
    try: K=strip_unroll(c.left,w)
    except AssertionError as e: print('strip fail',e,ltoks(c.left)); break
    print('  K:',ltoks(K)[-200:])
    if Nx=='R2':
        mm=HRE.search(conc(c.left).lstrip('0'))
        print('  H match:',bool(mm and mm.group(1)))
