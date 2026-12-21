import sys
from m4 import *
def mk(words,k):
    segs=[('0110',50)]+[(x,1) for x in words]+[('1001',k),('1000',1)]
    return Tape('0'*63,segs)
def rgrowth(words,n):
    tp=mk(words,100)
    for i in range(n):
        r=tp.block(4); tp.norm()
        assert r in (1,3),r
    sh=tp.show(); k=int(sh.split('r^')[1].split()[0])
    return k-100, sh
for ws in ['1100,0101,1100,0101,1101','1100,0100,1100,1101','1100,0100,0101','1100,0101','1100']:
    for n in (400,800):
        print(ws, n, rgrowth(ws.split(','),n))
