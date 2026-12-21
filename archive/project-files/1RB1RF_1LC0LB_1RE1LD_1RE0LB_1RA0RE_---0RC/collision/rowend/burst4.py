exec(open('exact.py').read())
import sys
L=60; C=int(sys.argv[1])
X=enc('[1100] [1100] [1101] 1^%d 0'%L)
res=[]
for c in range(1,C+1):
    X=sendx(0,X)[1]
    Y=X; out=None
    for n in range(400):
        Y=sendx(4,Y)[1]
        s=show(Y).split()[3:]
        non=[t for t in s[:-1] if not t.startswith('1')]
        if not non: out=0; break
        if non==['2','0']: out=1; break
    res.append(out)
print(''.join('?' if r is None else str(r) for r in res))
