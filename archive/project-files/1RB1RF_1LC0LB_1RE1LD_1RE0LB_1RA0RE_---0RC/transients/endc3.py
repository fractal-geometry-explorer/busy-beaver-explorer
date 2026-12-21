import sys
from m4 import *
segs=[('0110',50)]+[('1001',100),('1000',1)]
tp=Tape('0'*63,segs)
for i in range(20):
    r=tp.block(4); tp.norm(); print(i+1,'ret','ABCDEF'[r] if isinstance(r,int) else r, tp.show()[:150])
    if r not in (1,3): break
