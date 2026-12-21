import sys; sys.path.insert(0,'.'); sys.path.insert(0,'/home/user/work/fs')
import msim
from msim import *
from glue import ischeck_sym
from fparse import frames
s=Sim(); N=float(sys.argv[1]); a0=float(sys.argv[2])
while s.steps<N:
    c=s.c
    if ischeck_sym(c):
        li,ri=norm(c)
        st=s.steps
        if jump(s):
            if st>=a0:
                fr,tail=frames(li)
                li2,ri2=norm(s.c)
                print('%d %s top=%s tail=%r -> %s | right %s'%(st,'ABCDEF'[c.state],[f for _,f in fr[-3:]],tail[:10],[f for _,f in frames(li2)[0][-2:]], show_items(ri[:6])))
            continue
    s.move()
