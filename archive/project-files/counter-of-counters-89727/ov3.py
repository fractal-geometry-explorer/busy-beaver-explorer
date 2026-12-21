from sim import *
from gm import groups, fmt
import sys
N=int(sys.argv[1]); K=int(sys.argv[2])
m=TM()
while m.n<N or not m.isBright(): m.step()
# wait until head reaches left end region (p<=lo+2)
while m.p>m.lo+1: m.step()
print('bounce at',m.n)
mx=m.p; cnt=0
while cnt<K:
    m.step()
    if m.isBright(): print('Bright at',m.n); break
    if m.st=='B' and m.p>mx:
        mx=m.p; cnt+=1
        left=''.join(map(str,m.tape[m.lo:m.p]))
        g=groups(left)
        print(m.n, m.p-m.lo, fmt(g) if g else left[-30:], '|', ''.join(map(str,m.tape[m.p:m.p+32])))
