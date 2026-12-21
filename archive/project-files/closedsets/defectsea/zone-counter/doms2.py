import sys,collections
sys.argv=['x','x','none']
exec(open('zx2.py').read())
from dview import dv
def domsig(z,phi):
    s=dv(z,phi); segs=[]
    for i,c in enumerate(s):
        if c in 'Dab':
            if segs and segs[-1][0]==c: segs[-1][2]=i
            else: segs.append([c,i,i])
        elif c not in '.': segs.append([c,i,i])
    return s,segs
