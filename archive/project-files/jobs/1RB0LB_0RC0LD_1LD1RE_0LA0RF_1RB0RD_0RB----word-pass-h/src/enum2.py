import itertools, sys
from collections import Counter
from sim0rb import run, Halt, Outside
Lmax, R = int(sys.argv[1]), int(sys.argv[2])
c = Counter(); ex = {}
for L in range(1, Lmax+1):
    for t in itertools.product(['000','100','1010'], repeat=L):
        w = ''.join(t)
        try:
            S, ev = run([int(ch) for ch in w], R); k = 'survive' + ('+1011' if ev else '')
        except Halt as h: k = 'halt'
        except Outside as o: k = 'outside'
        c[k] += 1; ex.setdefault(k, w)
print(dict(c)); print(ex)
