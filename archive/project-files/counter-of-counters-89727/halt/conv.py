import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from group_pass import fmt
gs=[]; Y=[G.Blank()]
# start like macro_long: first frame (1, []) -> e=1, gs=[]
for k in range(200):
    r=G.core(gs)
    if r[0]=='ok': gs,Y,st=G.end_transition(r[1],Y)
    elif r[0]=='overflow':
        _,pre,g=r
        print('pass',k,'list far-first', fmt(list(reversed(gs))), '| pre', pre, 'g', g, '| Yold', G.ystr(Y)[:30])
        gs,Y,st=G.overflow(pre,g,Y)
        print('   -> groups', fmt(list(reversed(gs))), 'Y', G.ystr(Y))
    elif r[0]=='Eend':
        _,P,rr=r; reading=G.gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
        ng,Y,st=G.local(reading,4,Y,ctxleft=len(rr)>2); gs=ng+rr[2:]
