from sweep import sweep
import random
random.seed(5)
def D(k): return ''.join(random.choice(['01','10']) for _ in range(k))
bad=0
stepsinfo={}
for trial in range(400):
    n=random.randint(1,8); k=random.randint(0,6); R=D(random.randint(0,5))+'10'*3
    cases=[('S0','0'+'10'*n+'00'+R,'0'+'10'*n+'110'+R),
           ('S1','0'+'10'*n+'110'+R,'0'+'10'*(n+1)+'01'+R),
           ('S2','0'+'10'*n+'01'+R,'0'+'10'*n+'111'+R),
           ('S3','0'+'10'*n+'111'+'01'*k+'10'+R,'0'+'10'*(n+1)+'00'+'10'*k+'01'+R)]
    for name,a,b in cases:
        r=sweep(a)
        if r[0]!='ok' or r[1]!=b: bad+=1; print(name,n,k,a,r[1],b); continue
        stepsinfo.setdefault(name,set()).add((n,k if name=='S3' else 0,r[2]))
print('bad',bad)
import itertools
for name,s in stepsinfo.items():
    pts=sorted(s)[:6]; print(name,pts)
