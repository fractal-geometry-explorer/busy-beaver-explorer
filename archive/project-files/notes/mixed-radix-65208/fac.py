import sys; sys.path.insert(0,'/tmp/mr')
from sim import *
from collections import Counter
st=['>',[1],[]];t=1;N=int(sys.argv[1]);K=int(sys.argv[2])
facR=Counter();facL=Counter();n=0
while t<N:
    k,s=step(st);t+=s;n+=1
    if k=='HALT': print('HALT');break
    if n%997==0 or k in('<10','<0111/0'):
        r=out(st[2])+'0'*K; l=out(st[1])+'0'*K
        for i in range(len(r)-K+1): facR[r[i:i+K]]+=1
        for i in range(len(l)-K+1): facL[l[i:i+K]]+=1
print(n)
print('R',len(facR),sorted(facR)); print('L',len(facL),sorted(facL))
print('R has 010:',any('010' in f for f in facR))
