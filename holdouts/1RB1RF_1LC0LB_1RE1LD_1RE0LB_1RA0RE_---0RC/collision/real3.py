import os; HERE = os.path.dirname(os.path.abspath(__file__))
import subprocess, sys, random
from collections import Counter
exec(open(os.path.join(HERE, 'real.py')).read().split('random.seed')[0])
def front(X):
    k=X.find('1001'*3)
    while k>=0 and k%4: k=X.find('1001'*3,k+1)
    if k>=0: X=X[:k]
    ws=[X[i:i+4] for i in range(0,len(X),4)]
    j=len(ws)
    while j>0 and ws[j-1] in ('1000','1001','1011'): j-=1
    return ' '.join(ws[:j])
random.seed(int(sys.argv[1])); TR=int(sys.argv[2]); EP=int(sys.argv[3])
CYC3=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
for t in range(TR):
    X=random.choice(CYC3); alpha=1+random.random(); fr=[]
    for k in range(EP):
        c=int(alpha*2**k); arr=random.random()<0.5; N=2000+random.randint(0,500)
        Y,z=epoch(X,c,arr,N)
        if Y is None: fr.append('BAD '+z); break
        X=Y; fr.append(front(X))
    print(t, ' | '.join(fr[:4]), ' ... ', ' | '.join(fr[-3:]), 'len', len(X)//4, flush=True)
