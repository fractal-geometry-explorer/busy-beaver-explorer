import re
from cross import run_cross
from collections import Counter
L=open('p2lines.txt').read().split('\n')
C=Counter()
for i in range(0,len(L),2):
    m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',L[i])
    t,a,lo,left,right=m.groups()
    if left.endswith('001'): continue
    U=left[:-4]
    mm=re.search(r'0110((?:1000|1010)*)$',U)
    low=mm.group(1); pre=U[:mm.start()]
    hh=re.search(r'((?:0100|0101)*)$',pre); Hs=hh.group(1)
    lb=len(low)//4; hb=len(Hs)//4
    bH = -4-len(low)-4-len(Hs)   # boundary: cells >= bH are H..; cell bH-1 is Y's last
    bM = -4-len(low)             # boundary between marker and low
    s,cs=run_cross(left,right,[bH, bH+len(Hs), bM])
    C[(s,' '.join(cs[bH]) if cs[bH] else '-', ' '.join(cs[bH+len(Hs)]))]+=1
for k,v in C.most_common(): print(v,k)
