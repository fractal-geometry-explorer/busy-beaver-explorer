import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
from bbtools.machine import Machine
symtm.MAX_CARRY=8
M=sys.argv[1] if len(sys.argv)>1 else '1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF'
m=Machine.parse(M)
def S(n): return f'(10)^{n}+1 1'          # l <* S_word n, tape order
def D(n): return f'1 (11)^{n} 0 0'
def R(l,r): return f'L {l} A> 0 1 0 0 {r} R'
def Ls(lw,lastcell,r): return f'L {lw} B> {lastcell} 1 {r} R'      # CfgL start, head on last cell of left word
def Le(r): return f'L C> 1 {r} R'                                  # one step before CfgL L r
def Js(lw,lastcell,r): return f'L {lw} C> {lastcell} 1 0 0 {r} R'
def Je(r): return f'L B> 0 0 0 {r} R'                              # one step before CfgJ L r
RULES=[
 ('right',   R('',D('n')), R(S('n'),'')),
 ('left',    Ls('(10)^n+1','1',''), Le(D('n'))),
 ('blank',   R('','0 0 0'), None),
 ('even',    R('','(11)^n+1 0 0'), Le(D('n+1')+' 1 0')),
 ('restart', Ls('1 1 1 (01)^b 0','1',''), R('(01)^b+1','')),
 ('turnB',   Ls('1','1',D('n')), R('(01)^n+1','')),
 ('leftJ',   Js('(10)^n+1','1',''), Le(D('n+1'))),
 ('turnJ',   Js('1 1 1 (01)^b 0','1',''), R('(01)^b+2','')),
 ('defect1', R('','1 0 '+D(1)+' 1 (11)^m 0'), Le(D(0)+' '+D(0)+' '+D('m+1')+' 1')),
 ('defect2', R('','1 0 '+D('n+2')+' 1 (11)^m 0'), R('1 0 1 1 0 1 (11)^n (01)^m+2','1')),
 ('dblank0', R('','1 0 '+D(0)+' 0 0'), R('1 0 1 1 0 0 1','')),
 ('paired',  R('','(1010)^k '+D('n')), R('1 0 1 (1011)^k (01)^n','')),
 ('pairR',   R('','1 0 '+D('n+2')+' '+D('n+2')), None),
 # G2 forms of the four CfgJ rules (T3 in comments)
 ('collisionD', Ls('1 0 1 1 0','0',D('n')), Je(D('n+1')+' 1 0')),      # T3: CfgJ l (D(2+n) r)
 ('collide',    R('','1 0 '+D(0)+' '+D(0)), Je(D(1)+' 1 0 1 0')),     # T3: CfgJ l (D2 10 r)
 ('defect0D',   R('','1 0 '+D(0)+' '+D('m')), Je(D('m+1')+' 1 0 1 0')), # T3: CfgJ l (D(2+m) 10 r)
 ('defect0',    R('','1 0 '+D(0)+' 1 (11)^m 0'), Je(D('m+1')+' 1 0 1')), # T3: CfgJ l (1111 D(m) 1 r)
 ('finishP',    Ls('1 0 1 1 0 (01)^b 0','1',''), Je(D('b')+' 1 0')),   # T3: CfgJ l (D(1+b) r)
]
out=[]
for name,st,en in RULES:
    if en is None: continue
    try:
        th=symtm.prove(m,'g2_'+name,st,en,rotate=True,count_first=True,max_seg=40)
        out.append(th[0]); print('OK',name, file=sys.stderr)
    except Exception as e:
        print('FAIL',name,str(e)[:200], file=sys.stderr)
open('thms.lean','w').write('\n\n'.join(out))
