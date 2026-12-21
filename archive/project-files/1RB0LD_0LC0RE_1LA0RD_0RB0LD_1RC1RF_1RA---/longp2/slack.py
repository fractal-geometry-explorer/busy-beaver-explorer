import re,sys,sim
from parse_units import parse
from collections import Counter
# levels right-to-left; compute depth reached and the absorbing level's headroom (2^k - v - add) and how many levels remain to the left
def levels(units):
    out=[]
    for u in units:
        idxs=(4,3) if u[0]=='H' else (4,3,2,1)
        for idx in idxs: out.append(u[idx])
    return out
L=[l for l in open(sys.argv[1]).read().split('\n') if l.startswith('P2 ')]
for l in L:
    m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',l)
    t,a,lo,left,right=m.groups()
    if left.endswith('001'): continue
    units,rest=parse(left)
    lv=levels(units); add=3; d=0
    for b in lv:
        k=len(b); v=int(b,2) if b else 0
        if k==0: w=add
        else: w=(v+add)>>k
        d+=1
        if w==0: break
        add=3*w
    else: d=None
    print('%.1e depth %s of %d levels; absorbing level %s'%(int(t), d, len(lv), (len(lv[d-1]), int(lv[d-1],2) if lv[d-1] else 0) if d else 'NONE'))
