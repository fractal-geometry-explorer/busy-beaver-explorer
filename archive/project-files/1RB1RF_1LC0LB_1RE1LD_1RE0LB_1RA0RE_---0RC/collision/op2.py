import sys
sys.path.insert(0,'/tmp/col')
from scaled import sendS, show
X='110110011101'; m=10**9
X,m,_=sendS(X,m,'A'); print('after A',show(X,0))
for j in range(300001):
    if j<12 or j in (20,50,100,200,500,1000,2000,5000,10000,20000,50000,100000,200000,300000): print(j,len(X)//4,show(X,0)[:130],m-10**9,flush=True)
    X,m,_=sendS(X,m,'E')
