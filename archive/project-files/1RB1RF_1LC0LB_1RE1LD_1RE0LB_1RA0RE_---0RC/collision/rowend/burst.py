exec(open('exact.py').read())
import sys
# carries into saturated front + 1^L, then E-sends; report S(c) and how the near region clears
L=int(sys.argv[2])
for c in range(1,int(sys.argv[1])+1):
    X=enc('[1100] [1100] [1101] 1^%d 0'%L)
    for i in range(c):
        r=sendx(0,X); X=r[1]
    S=show(X)
    X=[1,1,1,0,0,0,1,0]+X  # arrival
    hist=[]
    for n in range(4000):
        r=sendx(4,X)
        if r[0]!='ok': hist.append('FAIL'); break
        X=r[1]
    s=show(X).split()
    print(c,'S=',' '.join(S.split()[3:]),'| after 4000:',' '.join(s[3:]))
