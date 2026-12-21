import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py/bbtools')
from rleaccel import Sim, INF
def check(m, K, back, q, d, L, R, target, maxmacro=10**8):
    s=Sim(m,K,prove=False,back=back); s.q,s.d=q,d; s.L=[r[:] for r in L]; s.R=[r[:] for r in R]
    tq,td,tL,tR=target
    while s.nmacro<maxmacro:
        s.run(s.nmacro+1)
        if s.halted or s.nonhalt: return ('ended',s.halted,s.nonhalt)
        if s.q==tq and s.d==td and s.L==tL and s.R==tR: return ('reached',s.nmacro,s.steps)
    return ('timeout',)
if __name__=='__main__':
    m='1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB'
    for x in (153610, 1002, 30):
        print(x, check(m,1,0,1,-1,[[0,INF]],[[0,INF],[1,x]],(1,-1,[[0,INF]],[[0,INF],[1,x+24]])))
