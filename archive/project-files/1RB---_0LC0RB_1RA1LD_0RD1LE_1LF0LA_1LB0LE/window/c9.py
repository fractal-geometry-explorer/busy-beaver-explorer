import sys; sys.path.insert(0,'.')
from vx import VX,M1
from epochmap import counter
E=int(sys.argv[1]); V=int(sys.argv[2]); PL=int(sys.argv[3]) if len(sys.argv)>3 else 159
x=VX(M1); x.start()
while x.round_no<4*E: x.round()
X=counter(x)
y=VX(M1); y.t=[int(c) for c in X]; y.V(0,2047); y.t=y.t[1:]
for v in range(V): y.V(0,1)
print(''.join(map(str,y.t[:PL])))
