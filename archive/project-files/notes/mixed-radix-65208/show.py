import sys; sys.path.insert(0,'/tmp/mr')
from sim import *
st=['>',[1],[]];t=1;N=int(sys.argv[1]);shown=0
while t<N:
    k,s=step(st);t+=s
    if k in('<10','<0111/0') and t>N//2 and shown<6:
        shown+=1;print(k,t);print(' L',tok(out(st[1]),LT));print(' R',tok(out(st[2]),RT))
