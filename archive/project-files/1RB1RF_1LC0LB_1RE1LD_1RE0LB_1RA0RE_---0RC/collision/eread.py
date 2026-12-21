import sys, itertools
sys.path.insert(0,'/tmp/col')
from scaled import T
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
STD={x:i for i,x in enumerate(CYC[3][0])}
SAT3='110011001101'; W={0:'1000',1:'1001',2:'1011'}
def esend(t):
    # t: list, zero words in front (4), head from 0 in E; returns maxpos
    h=0; st='E'; mx=0
    while h>=0:
        o=T[st][t[h]]; assert o, 'halt'
        t[h],d,st=o; h+=d; mx=max(mx,h)
    assert st in 'BD'
    return mx
from collections import Counter
res=Counter()
for L in range(0,7):
  for ds in itertools.product(range(3),repeat=L):
    D=''.join(W[d] for d in ds)
    t=[int(c) for c in '0110'*4+SAT3+D+'1001'*400+'1']+[0]*40
    mxw=0
    for j in range(1,200):
        mx=esend(t); mxw=max(mxw,(mx-16)//4)
        s=''.join(map(str,t[16:]))
        x=s[:12]
        if x in STD and s[12:].startswith('1001'*0):
            # find D after rows
            rest=s[12:]; r=0
            while rest.startswith('1001'): rest=rest[4:]; r+=1
            # compare: rest should start with D minus its leading 1-digits? record
            break
    key=(j, STD.get(x), mxw)
    # check D preserved somewhere: s[12:] == '1001'*r + D' where D' == D
    ok = s[12:12+4*r+len(D)].endswith(D) if D else True
    res[(j,STD.get(x),mxw-0, ok)]+=1
for k,v in sorted(res.items()): print(k,v)
