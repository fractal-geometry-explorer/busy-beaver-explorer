exec(open('exact.py').read())
import sys
X=enc(sys.argv[1]); n=int(sys.argv[2]); every=int(sys.argv[3])
for i in range(n):
    r=sendx(4,X)
    if r[0]!='ok': print(i,r); break
    X=r[1]
    if i%every==0:
        s=show(X).split(); z=s.count('[0110]'); print(i,' '.join(x for x in s if x!='[0110]'),'Z=',z, 'nonzero after zeros:', s[-1])
