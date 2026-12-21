from sim import *
from gm import groups, fmt
import sys
N=int(sys.argv[1]); M=int(sys.argv[2])
m=TM()
while m.n<N: m.step()
lastdir=0
while m.n<M:
    p0=m.p; s0=m.st; m.step(); d=m.p-p0
    if d!=lastdir:
        left=''.join(map(str,m.tape[m.lo:p0]))
        g=groups(left)
        print(m.n-1, s0, 'R->L' if d<0 else 'L->R', p0-m.lo, (fmt(g)[-40:] if g else '?'+left[-16:]), '|', ''.join(map(str,m.tape[p0:p0+24])))
    lastdir=d
