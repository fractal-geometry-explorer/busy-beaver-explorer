from sim import *
import sys
m=TM(); N=int(float(sys.argv[1])); K=int(sys.argv[2])
while m.n<N or not m.isBright(): m.step()
hi=m.hi
def show():
    return ''.join(map(str,m.tape[m.p-30:m.p]))+'|'+m.st+'|'+''.join(map(str,m.tape[m.p:m.p+12]))
for i in range(K):
    print(m.n, m.p-hi, show()); m.step()
