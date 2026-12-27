# independent check with the repo's Python cell-level trip rules
import sys; sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..'))
from model4 import trip,strip,post_E
from visits import pairs
M,r,K=map(int,sys.argv[1:4]);X=[M+int(x) for x in sys.argv[4:]]
def F(T):
    w=(M+2)//3; c=[0]
    for j in range(w): c+=[1]*max(2*M-1-6*j,1)+[0,0,1,0,0]
    for _ in range(r): c+=[1,1,1,0,0]
    c+=[1,1,1]; out=[]
    for t in T:
        k,R=post_E(c); out.append((k+1)//2)
        for _ in range(t): R=strip(trip(R))
        c=[0]+R
    return out
for g in range(1,K+1): X=F(X); print('gen',g,'min',min(X)-M,'at',X.index(min(X)))
