import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from loc import *
from bbtools.symtm import Rep
from gen_cycle import S, ltoks
from gen_wallcycle import strip_unroll
S21,S32,S23,S6,S34,S44=S['R2L2'],S['R3L3'],S['L2R3'],'001010',S['L3R4'],S['R4L4']
PK='1101010'
def endswith(toks,word):
    try: strip_unroll(toks,word); return True
    except Exception: return False
def step_rule(st,left):
    if st=='A' and endswith(left,PK):
        l=list(strip_unroll(left,PK))
        while True:
            if isinstance(l[-1],Rep) and list(l[-1].word)==[1,0]: l.pop(); continue
            if len(l)>=2 and l[-2:]==[1,0]: l=l[:-2]; continue
            break
        l=strip_unroll(l,'0100'); return l,'0'+S34,'D'
    if st=='A' and endswith(left,S21): return strip_unroll(left,S21),'0'+S23,'R2'
    if st=='A' and endswith(left,S44): return strip_unroll(left,S44),'000','R4'
    if st=='F' and endswith(left,S32): return strip_unroll(left,S32),'0'+S6,'R3'
    if st=='A':
        global fresh
        fresh+=1
        return list(left)+tokens(f'(01)^e{fresh}+6'),'0'+'001010','E'
    raise RuntimeError('no rule')
s=sys.argv[1]; N=int(sys.argv[2]); fresh=0
from bbtools.symtm import tokens
from zx import is_anchor
for k in range(N):
    import re
    c=Config.parse(s); r='nostop'
    def stopf(c):
        if c.state!=0: return False
        t=ltoks(c.left)
        return is_anchor(c.left[1:]) and stopf.armed and not (k==0 and c.steps.is_zero())
    stopf.armed=False
    try:
        run(m,c,lambda c: (setattr(stopf,'armed',True) if c.state!=0 else None) or stopf(c),max_moves=10**6)
        r='ANCHOR'
    except TouchContext: r='touch'
    except Exception as e: print('ERR',type(e).__name__,e); break
    st='ABCDEF'[c.state]
    print(f'[{k}] {st} {r}\n   L: {ltoks(c.left)}\n   R: {ltoks(c.right)}')
    if r=='ANCHOR': print('   *** anchor before T'); break
    if r!='touch' or not ltoks(c.right).startswith('T'): print('stop'); break
    try: l,ctx,kind=step_rule(st,c.left[1:])
    except Exception as e: print('no rule',e); break
    print('   pass',kind)
    s='L '+ltoks(l)+' B> '+' '.join(ctx)+' T'
