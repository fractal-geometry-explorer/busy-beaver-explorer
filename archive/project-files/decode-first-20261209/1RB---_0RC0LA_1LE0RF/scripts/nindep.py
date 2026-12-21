from sweep import sweep
import random,re
random.seed(1)
bad=0;tot=0
for trial in range(300):
    c=''.join(random.choice('01') for _ in range(random.randint(3,14)))+'0'+'10'*6
    res=set()
    for n in range(2,9,2):
        r=sweep('0'+'10'*n+c)
        if r[0]!='ok': res.add(r[0]);continue
        w=r[1]; m=re.match(r'0(10)*',w)
        res.add((r[1][1+2*n:], r[2]-16*n))
    tot+=1
    if len(res)>1: bad+=1; print(c,res)
print(bad,tot)
