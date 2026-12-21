import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
from vx import *
x=VX(M1); x.start()
while x.round_no<4*20: x.round()
T={'0110','0010','1100','0000'}
for r in range(8):
    w=x.word()+'0'*8
    L=len(w)
    res=[]
    for ph in range(4):
        # find smallest start s≡ph mod 4 such that w[s:] all tokens
        s=None
        for st in range(ph, L, 4):
            if all(w[i:i+4] in T for i in range(st, L-4, 4)): s=st; break
        res.append(s)
    print(x.round_no, res, 'len',len(w))
    x.round()
