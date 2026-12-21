import subprocess, random
from collections import Counter
exec(open('real.py').read().split('random.seed(')[0])
exec(open('real3.py').read().split('random.seed(')[1].split('def front')[0][0:0])
def front(X):
    k=X.find('1001'*3)
    while k>=0 and k%4: k=X.find('1001'*3,k+1)
    if k>=0: X=X[:k]
    ws=[X[i:i+4] for i in range(0,len(X),4)]
    j=len(ws)
    while j>0 and ws[j-1] in ('1000','1001','1011'): j-=1
    return ' '.join(ws[:j])
random.seed(5); res=Counter()
for F in ['1101101101101101','0111101101101101']:
  for t in range(150):
    D=''.join(random.choice(['1000','1001','1011']) for _ in range(random.randint(0,12)))
    c=random.choice([0,1,2,3,5,17,100,1000,5000]); arr=random.randint(0,1)
    Y,z=epoch(F+D,c,arr,2500)
    res[(F[:8],'BAD '+z if Y is None else front(Y), z if Y is not None else None)]+=1
for k,v in sorted(res.items(),key=lambda kv:-kv[1]): print(v,k)
