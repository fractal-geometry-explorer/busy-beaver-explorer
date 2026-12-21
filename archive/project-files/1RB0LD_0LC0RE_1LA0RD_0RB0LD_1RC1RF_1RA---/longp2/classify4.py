import re,sim
from collections import Counter
L=open('p2lines.txt').read().split('\n')
C=Counter(); rows=[]
for i in range(0,len(L),2):
    m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',L[i])
    t,a,lo,left,right=m.groups()
    if left.endswith('001'): continue
    U=left[:-4]
    mm=re.search(r'0110((?:1000|1010)*)$',U)
    low=mm.group(1); bits=''.join('0' if low[j:j+4]=='1000' else '1' for j in range(0,len(low),4))
    pre=U[:mm.start()]
    hh=re.search(r'((?:0100|0101)*)$',pre); H=hh.group(1)
    s,st,mn,tape=sim.excursion(left,right)
    # cell positions relative to a: low occupies [-4-len(low), -4), marker [-8-len(low), -4-len(low)), H [-8-len(low)-len(H), ...)
    lowstart=-4-len(low); Hstart=lowstart-4-len(H)
    n=len(left)
    # which cells changed?
    after=''.join(str(tape.get(q,0)) for q in range(-n,0))
    ch=[q for q in range(-n,0) if after[q+n]!=left[q+n]]
    lowest=min(ch)
    cls='a:low' if lowest>=lowstart else ('b:H' if lowest>=Hstart else 'c:Y')
    C[(cls,len(bits) if len(bits)<3 else '3+')]+=1
    rows.append((cls,len(bits),st,lowest-Hstart))
print(C)
for r in sorted(rows): print(r)
