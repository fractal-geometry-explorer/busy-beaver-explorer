import sys, random; sys.path.insert(0,'.')
from vx import VX,M1
P='0110110011000110110011001100110011000110110011000110011011001100011011000110011011000110110001101100110011000110110011000110110001100110011011001100110011000110'
T={'a':'0110','b':'0010','D':'1100','z':'0000'}
TOK={'0110','0010','1100','0000'}
def jpos(t):
    s=''.join(map(str,t)).rstrip('0'); s+='0'*((-len(s))%4)
    i=0
    while i+4<=len(s) and s[i:i+4] in TOK: i+=4
    return i//4, len(s)//4
Y=sys.argv[1]
X=P+''.join(T[c] for c in Y)
y=VX(M1); y.t=[int(c) for c in X]; y.V(0,2047); y.t=y.t[1:]
v=0; last=None
while v<253954:
    y.V(0,1); v+=1
    j=jpos(y.t)
    if j!=last: print('visit',v,'junction at token',j); last=j
    if j[0]==j[1]: break
