from sim import *
from gm import groups, fmt
import sys
N=int(sys.argv[1]); K=int(sys.argv[2])
m=TM()
while m.n<N or not m.isBright(): m.step()
print('start',m.n, fmt(groups(''.join(map(str,m.tape[m.lo:m.p])))))
lastdir=1; mx=-1; cnt=0
prevp=m.p
while cnt<K:
    p0=m.p; st0=m.st
    m.step()
    d=m.p-p0
    if d<0 and lastdir>0:  # local max reached at p0
        # print tape left of p0 (inclusive?) and right part summary
        left=''.join(map(str,m.tape[m.lo:p0]))
        right=''.join(map(str,m.tape[p0:p0+40]))
        cnt+=1
        if p0>mx:
            mx=p0
            print(m.n, st0, p0-m.lo, fmt(groups(left) or [('?',0)])[-120:], '|', right)
    lastdir=d
    if m.isBright(): print('Bright at',m.n); break
