import sys, random
sys.path.insert(0,'/tmp/col')
from scaled import sendS, show, Halt
from collections import Counter
AD={'1000','1001','1011'}
def form(X):
    ws=[X[i:i+4] for i in range(0,len(X),4)]
    j=len(ws)
    while j>0 and ws[j-1] in AD: j-=1
    return ' '.join(ws[:j])
def flow(X,N=4000):
    m=10**9
    try:
        for _ in range(N):
            X,m,_=sendS(X,m,'E')
            while X.startswith('0110'): X=X[4:]
    except (Halt,AssertionError) as h: return 'BAD '+repr(h)[:30]
    return form(X)[:40]+' len%d'%(len(X)//4)
Fs={'V3':['110110011101','110110000101','110110001101'],'K2':['11000101','11001101','11011101'],'K1':['1101']}
for name,L in Fs.items():
    for F in L:
        res=Counter(); sat=Counter()
        X=F; m=10**9
        for c in range(1,121):
            X,m,_=sendS(X,m,'A')
            sat[form(X)]+=1
            if c>=4:
                for arr in (0,1):
                    res[(arr,flow(('11100010' if arr else '')+X))]+=1
        print(name,show(F,0),'saturated fronts',dict(sat))
        for k,v in res.items(): print('    ',v,k)
