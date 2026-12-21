exec(open('exact.py').read())
import sys
L=400; C=int(sys.argv[1])
X=enc('[1100] [1100] [1101] 1^%d 0'%L)
res=[]
for c in range(1,C+1):
    X=sendx(0,X)[1]
    Y=X
    for n in range(700): Y=sendx(4,Y)[1]
    s=show(Y).split()[3:-1]
    non=[t for t in s if not t.startswith('1')]
    res.append('0' if not non else ('1' if non==['2','0'] else '?'))
print(''.join(res))
