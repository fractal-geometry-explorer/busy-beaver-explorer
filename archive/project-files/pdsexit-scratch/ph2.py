import sys, itertools
sys.path.insert(0, '.')
import zonemap as Z
from collections import Counter
res = Counter(); ex = {}
for n in range(0, 9):
    for L in itertools.product((0, 1), repeat=n):
        L = list(L)
        for r in (0, 1, 2):
            bb = len(L) + 14
            out = Z.arun(("L", [1, 1, 1] + [0, 1, 1] * r + [1] + L, [1, 1, 0] * bb, [1, 1, 0], [1, 1, 0] * bb + [1], Z.F), Z.decode_s, Z.fuel(len(L)))
            k = (out[0], r)
            res[k] += 1; ex.setdefault(k, L)
print(res); print(ex)
