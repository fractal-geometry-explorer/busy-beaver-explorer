import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from loc import *
from gen_cycle import S, ltoks
from gen_wallcycle import strip_unroll
def fmt(c, restore=False):
    r=list(c.right)
    if restore: r[0]=0
    return ltoks(c.left)+' '+'ABCDEF'[c.state]+'> '+ltoks(r)
XO,AO,BO=sys.argv[1:4]
s1=f'L (01)^x+{XO} 0 0 1 1 0 0 1 0 1 0 1 0 1 0 (10)^a+{AO} (01)^b+{BO} B> 0 0 0 1 0 1 0 1 T'
c,r=go(s1); print('d1',s1,'\n  ->',fmt(c),r)
left=strip_unroll(c.left[1:],S['R3L3'])
s2='L '+ltoks(left)+' '+' '.join(S['R3L3'])+' B> 0 0 0 1 0 1 0 T'
c,r=go(s2); print('d2',s2,'\n  ->',fmt(c),r)
left=strip_unroll(c.left[1:],S['R2L2'])
s3='Y '+' '.join(S['R2L2'])+' '+ltoks(left)+' B> 0 0 0 1 0 1 0 1 T'
c,r=go(s3); print('d3',s3,'\n  ->',fmt(c,True),r)
rt=list(c.right); rt[0]=0
exec(open('explore.py').read().split('P=int')[0])
X=strip_front(rt[:-1],'0'+S['L2R3'])
print('X3:',ltoks(X))
seq=[('L2','R3','L3','F'),('L3','R4','L4','A'),('L4','R1','L1','B')]
for (Lp,Rn,Ln,st) in seq:
    sw=S[Lp+Rn] if Rn!='R1' else '00'
    s=f'L {st}> '+ltoks(X)+' T'
    c,r=go(s); print(Rn,s,'\n  ->',fmt(c),r)
    left=c.left[1:]
    left=strip_unroll(left,S[Rn+Ln])
    s='Y '+' '.join(S[Rn+Ln])+' '+ltoks(left)+' B> 0 '+' '.join(S[Ln+{'L3':'R4','L4':'R1','L1':'R2'}[Ln]] if Ln!='L4' else '00')+' T'
    c,r=go(s); print(Ln,s,'\n  ->',fmt(c,True),r)
    rt=list(c.right); rt[0]=0
    X=strip_front(rt[:-1],'0'+(S[Ln+{'L3':'R4','L4':'R1','L1':'R2'}[Ln]] if Ln!='L4' else '00'))
    print('X:',ltoks(X))
