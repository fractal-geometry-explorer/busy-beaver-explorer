import sys; sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
import bbtools.symtm as _S; _S.MAX_CARRY=10
from bbtools.machine import Machine
from bbtools.symtm import *
m=Machine.parse('1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA')
D={'a':'01011111111111','b':'010111','c':'01010111111111','d':'01010101111111','w':'0101111111','W':'01011111','f':'0101010111111111'}
def runto(s, stop, maxm=5000):
    c=Config.parse(s) if isinstance(s,str) else s
    try:
        run(m,c,stop,max_moves=maxm)
        return 'ok',c
    except Exception as e: return type(e).__name__+' '+str(e), c
def carry(tok):
    st,c=runto(f"L {D[tok]} B> 001 R", lambda c: c.state==1 and len(c.left)==1 and c.right[:3]==[0,0,1] and not c.steps.is_zero())
    return st,c
for t in 'abcdwWf':
    st,c=carry(t)
    print(t, st, c, c.steps)
CV={'W':'01010010','a':'01010010010010','d':'01010101010010','w':'0101010010'}
print('--- return')
for X in 'EC':
    for t in CV:
        st,c=runto(f"L {X}> {CV[t]} R", lambda c: False)
        print(X,t,st,''.join(map(str,c.left[1:])),'state',c,c.steps)
print('--- ends')
for e in ['01','010101']:
    st,c=runto(f"L {e} B> 0^inf", lambda c: c.state==1 and len(c.left)==1 and c.right[:3]==[0,0,1])
    print(e,st,c,c.steps)
    Rend=' '.join(map(str,c.right[3:-1]))+' 0^inf'
    for X in 'C':
        st,c=runto(f"L 0 1 0 {X}> {Rend}", lambda c: c.state==1 and c.right==[Blank()] or (c.state==1 and len(c.right)==2 and c.right[0]==0), maxm=200)
        print('  return',X,st,c,c.steps)
