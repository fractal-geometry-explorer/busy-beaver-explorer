import random
P='oDDoDDDDDoDDooDDoDooDoDoDDDoDDoDoooDDDDo'
def carry(n,w):
    out=[]
    for t in w:
        if t=='D': out.append('D'); n*=2
        elif t=='o': out.append('i' if n%2 else 'o'); n//=2
        else: out.append('o' if n%2 else 'i'); n=(n+1)//2
    return n,''.join(out)
def randf(L):
    # random walk with prefix excess<=1 of P f, total 0
    e=sum(1 if c!='D' else -1 for c in P)
    s=''
    while len(s)<L or e!=0:
        if e>=1: c='D'
        elif len(s)>=L: c=random.choice('oi')
        else: c=random.choice('Doi')
        s+=c; e+= -1 if c=='D' else 1
    return s
random.seed(1)
from collections import Counter
C=Counter()
for _ in range(2000):
    f=randf(random.randint(5,200))
    n,_=carry(2047,P+f); C[n]+=1
print(C)
for f in ['', 'iD'*50, 'oD'*50, 'Di'*0, 'iDoD'*20,'DiiD'*10]:
    ok=True
    e=0;ok2=True
    for c in P+f:
        if e>1: ok2=False
        e+= -1 if c=='D' else 1
    print(f[:10], 'valid' if ok2 and e==0 else 'INVALID e=%d'%e, [carry(n,P+f)[0]-n for n in (1,2,3,100,2047,4096,12345)])
# value of P
def val(w):
    v=0.0;wt=0
    for c in w:
        if c=='D': wt-=1
        else:
            if c=='i': v+=2.0**wt
            wt+=1
    return v,wt
print(val(P))
