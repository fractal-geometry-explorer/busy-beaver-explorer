import sys
sys.path.insert(0,'/tmp/col')
import zsend; zsend.PAD=300
from zsend import zsend as zs
from scaled import show
H='110111101101'; X=H; m=10**9; Z=0
from scaled import sendS
for _ in range(2): X,m,_=sendS(X,m,"A")
print('after carries',show(X,0),Z)
for j in range(1,20001):
    X,m,dz=zs(X,m,'E'); Z+=dz
    if j in (1,2,5,10,20,50,100,200,500,1000,2000,5000,10000,20000): print(j,'zero words gained',Z,'len',len(X)//4,show(X,0)[:100],flush=True)
