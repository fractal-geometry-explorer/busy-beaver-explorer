import sys; sys.path.insert(0,'.'); sys.path.insert(0,'/home/user/work/fs')
import msim
from msim import *
from glue import ischeck_sym
from fgram import stack, enc
s=Sim(); N=float(sys.argv[2]); a0=float(sys.argv[1]); K=int(sys.argv[3]) if len(sys.argv)>3 else 5
def show(c):
    L,R=norm(c); st,tail=stack(L[-200:])
    rs,v=enc(R[:12],BIG=2)
    return ' '.join('%s(%d,%d,%s)'%(sep[-4:],j,a,b) for sep,j,a,b in st[-K:])+' ~'+tail[:12], R
while s.steps<N:
    c=s.c
    if ischeck_sym(c):
        st0=s.steps; v,R=show(c); stt='ABCDEF'[c.state]
        if jump(s):
            if st0>=a0: print('%10d %s %s  >> %s'%(st0,stt,v,show_items(R[:7])))
            continue
    s.move()
