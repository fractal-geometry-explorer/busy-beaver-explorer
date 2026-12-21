import sys
sys.path.insert(0,'/tmp/col')
from scaled import sendS, show
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
X=CYC[3][0][1]; m=10**9
for c in range(9): X,m,_=sendS(X,m,'A')
print(show(X,0))
for j in range(200001):
    if j in (0,1,2,3,5,10,20,50,100,200,500,1000,2000,5000,10000,20000,50000,100000,200000): print(j,len(X)//4,show(X,0)[:150],m-10**9)
    X,m,_=sendS(X,m,'E')
