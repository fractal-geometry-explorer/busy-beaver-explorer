import sys; sys.path.insert(0,'.'); sys.path.insert(0,'/home/user/work/fs')
import msim
from msim import *
from glue import ischeck_sym
from fparse import frames, enc
s=Sim(); a=float(sys.argv[1]); b=float(sys.argv[2])
while s.steps<b:
    c=s.c
    if ischeck_sym(c):
        if s.steps>=a:
            li,ri=norm(c)
            fr,tail=frames(li)
            rs,_=enc(ri)
            print('%9d %s> '%(s.steps,'ABCDEF'[c.state]), ' | '.join('%s(%d,%d,%d)'%(sep,*f) for sep,f in fr[-4:]), ' ||', tail, ' >>', rs[:30])
        if jump(s): continue
    s.move()
