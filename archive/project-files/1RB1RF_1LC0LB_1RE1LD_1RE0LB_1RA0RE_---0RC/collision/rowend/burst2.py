exec(open('exact.py').read())
import sys
# after the burst, count trips until the region before the row end is all 1s, and where defects go
L=int(sys.argv[2])
for c in range(1,int(sys.argv[1])+1):
    X=enc('[1100] [1100] [1101] 1^%d 0'%L)
    for i in range(c):
        r=sendx(0,X); X=r[1]
    S=' '.join(show(X).split()[3:])
    clear=None
    for n in range(3000):
        r=sendx(4,X)
        if r[0]!='ok': print(c,'FAIL'); break
        X=r[1]
        s=show(X).split()[3:]
        nonone=[t for t in s[:-1] if not t.startswith('1')]
        if not nonone and clear is None: clear=(n,' '.join(s))
    print(c,'S=',S[:40],'| clear at',clear)
