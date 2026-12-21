from loc import *
from gen_cycle import ltoks, S
from gen_wallcycle import strip_unroll
from bbtools.symtm import prove
sp=' '.join
s21,s23,s32,s6=S['R2L2'],S['L2R3'],S['R3L3'],'001010'
def strip(c,word):
    return ltoks(strip_unroll(c.left[1:],word))
# o1: R2 over ODD region
o1s='Y '+sp(s21)+' A> (10)^x+6 1 0 0 1 (01)^y+6 0 0 1 0 1 0 0 1 (01)^q+6 0 0 1 0 1 0 T'
c=go(o1s)[0]; assert 'ABCDEF'[c.state]=='A'
OD1=strip(c,s21); print('OD1:',OD1)
o2s=f'Y {OD1} B> 0 {sp(s23)} T'
c,r=go(o2s); show(c,r)
R2=ltoks(c.right)[2:]  # drop first symbol (placeholder) -> after '1 '
assert R2.startswith('0 0 1 0 1 0 1 ')
t1=R2[len('0 0 1 0 1 0 1 '):]
print('t1:',t1)
o3s=f'Y {sp(s32)} F> {t1}'
c,r=go(o3s); show(c,r)
OD3=strip(c,s32); print('OD3:',OD3)
o4s=f'Y {OD3} B> 0 {sp(s6)} (10)^p+3 1 0 0 1 (01)^r+3 0 0 1 0 1 0 T'
c,r=go(o4s); show(c,r)
print('--- with right end')
import zx
from bbtools.symtm import run, TouchContext
for tail in ['0 1 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 T']:
    c=Config.parse(f'Y {OD3} B> 0 {sp(s6)} {tail}')
    def f(c): return c.state==0 and zx.is_anchor(c.left[1:])
    try: run(m,c,f,max_moves=10**6); print('ANCHOR',c.steps); show(c,'a')
    except TouchContext: show(c,'touch')
