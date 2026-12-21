from sim import *
from gm import groups, fmt
import sys
N=int(sys.argv[1]); K=int(sys.argv[2]); every=int(sys.argv[3]) if len(sys.argv)>3 else 1
m=TM()
while m.n<N or not m.isBright(): m.step()
lo0=m.lo
print('start',m.n, fmt(groups(''.join(map(str,m.tape[m.lo:m.p])))))
lastdir=1; cnt=0; turns=[]
while cnt<K:
    p0=m.p; st0=m.st
    m.step()
    d=m.p-p0
    if d<0 and lastdir>0:
        cnt+=1
        if cnt%every==0:
            left=''.join(map(str,m.tape[m.lo:p0+1]))
            print(m.n, st0, p0-lo0, ''.join(map(str,m.tape[p0-30:p0])),'|',''.join(map(str,m.tape[p0:p0+30])))
    lastdir=d
    if m.isBright(): print('Bright at',m.n); break
