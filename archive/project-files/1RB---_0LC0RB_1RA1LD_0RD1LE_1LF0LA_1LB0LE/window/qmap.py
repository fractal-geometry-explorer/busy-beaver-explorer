import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
from vx import *
F0="0011100"+"1100"*8+"0110"+"01"+"0110"*11+"0"
def getX(x):
    w=x.word()
    while w.startswith('00110'): w=w[5:]
    return w[len(F0):]
x=VX(M1); x.start()
while x.round_no<4*7: x.round()
X=getX(x)
for e in range(7,30):
    for j in range(4): x.round()
    Xr=getX(x)
    y=VX(M1); y.t=[int(c) for c in X]; y.V(0,2047)
    first=y.t[0]; y.t=y.t[1:]; y.V(0,253954)
    Xq=''.join(map(str,y.t)).rstrip('0')
    print(e, first, Xq==Xr.rstrip('0'), len(Xr))
    X=Xr
