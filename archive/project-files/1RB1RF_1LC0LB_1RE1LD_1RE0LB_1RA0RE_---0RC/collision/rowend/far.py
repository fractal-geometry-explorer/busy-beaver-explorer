exec(open('exact.py').read())
import sys
X=enc(sys.argv[1]); n=int(sys.argv[2])
last=None
for i in range(n):
    r=sendx(4,X)
    if r[0]!='ok': print(i,r); break
    X=r[1]; s=show(X); far=' '.join(s.split()[3:])
    if far!=last: print(i,s); last=far
