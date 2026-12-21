from sim import *
import sys,re
N=int(sys.argv[1]); ZP=sys.argv[2] if len(sys.argv)>2 else '00101001'
m=TM()
while m.n<N: m.step()
y=''.join(map(str,m.tape[m.p+1:m.hi+1]))
print('state',m.st,'head cell',m.tape[m.p],'len',len(y))
out=[];i=0;lit=''
while i<len(y):
    k=0
    while y[i+8*k:i+8*k+8]==ZP: k+=1
    if k>=2:
        if lit: out.append(lit); lit=''
        out.append('Z^%d'%k); i+=8*k
    else:
        lit+=y[i]; i+=1
if lit: out.append(lit)
print(' '.join(out))
