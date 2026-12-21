import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
from vx import *
F0="0011100"+"1100"*8+"0110"+"01"+"0110"*11+"0"
L=len(F0)
x=VX(M1); x.start()
while x.round_no%4: x.round()
def split(w):
    e=0
    while w.startswith('00110'): w=w[5:]; e+=1
    return e,w
for ep in range(30):
    e,w=split(x.word())
    ok=w.startswith(F0)
    p=5*e+L
    tot={}
    for j in range(4):
        x.prof={}
        x.round()
        for d in range(-3,8):
            tot[d]=tot.get(d,0)+x.prof.get(p+j+d,0)
    e2,w2=split(x.word())
    print(x.round_no, e, ok, {d:tot[d] for d in tot if tot[d]})
