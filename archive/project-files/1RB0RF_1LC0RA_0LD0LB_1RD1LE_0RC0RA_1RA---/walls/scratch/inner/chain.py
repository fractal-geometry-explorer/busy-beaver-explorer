import sys; sys.path.insert(0,'/home/user/w5')
from mid import *
from gen_wallcycle import strip_unroll
from bbtools.symtm import tokens
sp=' '.join
S21,S23,S32,S6=S['R2L2'],S['L2R3'],S['R3L3'],'001010'
def ends(left,w):
    try: strip_unroll(left,w); return True
    except Exception: return False
st=sys.argv[1]; N=int(sys.argv[2])
for k in range(N):
    c=Config.parse(st)
    def stopf(c):
        if c.state!=0: stopf.armed=True; return False
        return stopf.armed and is_anchor(c.left[1:])
    stopf.armed=False
    try: run(m,c,stopf,max_moves=10**7); r='ANCHOR'
    except TouchContext: r='touch'
    s='ABCDEF'[c.state]; L=ltoks(c.left); R=ltoks(c.right)
    print(f'[{k}] {r} {s}\n  L: {L}\n  R: {R}')
    if r=='ANCHOR': break
    if R.startswith('T'):
        left=c.left[1:]
        if s=='A' and ends(left,S21): st='t '+ltoks(strip_unroll(left,S21))+' B> 0 '+sp(S23)+' T'; print('  right turn R2'); continue
        if s=='F' and ends(left,S32): st='t '+ltoks(strip_unroll(left,S32))+' B> 0 '+sp(S6)+' T'; print('  right turn R3'); continue
        print('  no rule'); break
    if L.startswith('t'):
        print('  left touch -> pass over left pairs then wall turn: stop'); break
