exec(open('exact.py').read())
import sys
def g(v): return v//3 + (4 if v%3==2 else 0)
def out(v):
    while v not in (0,5): v=g(v)
    return '1' if v==5 else '0'
L=400; C=int(sys.argv[1]); st=int(sys.argv[2])
X=enc('[1100] [1100] [1101] 1^%d 0'%L)
ok=bad=0
for c in range(1,C+1):
    X=sendx(0,X)[1]
    if c%st: continue
    Y=X
    for n in range(800): Y=sendx(4,Y)[1]
    s=show(Y).split()[3:-1]
    non=[t for t in s if not t.startswith('1')]
    o='0' if not non else ('1' if non==['2','0'] else '?')
    if o==out(2*c): ok+=1
    else: bad+=1; print('mismatch',c,o)
print('ok',ok,'bad',bad)
