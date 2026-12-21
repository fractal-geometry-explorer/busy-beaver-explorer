import sys, itertools
sys.path.insert(0, '.')
import zonemap as Z
from collections import Counter
# instrumented copy: why stuck
def why(W, b1):
    c = ("L", list(W), [0] + [1, 1, 0] * b1, [1, 1, 0], [1, 1, 0] * (len(W) + 14) + [1], Z.A)
    for f in (Z.fuel(len(W)), 4 * Z.fuel(len(W))):
        r = Z.arun(c, Z.decode_j, f)
        if r[0] != 'stuck': return r[0] + ('-morefuel' if f > Z.fuel(len(W)) else '')
    return 'stuck'
cnt = Counter(); ex = {}
for n in range(0, 9):
    for W in itertools.product((0, 1), repeat=n):
        k = why(list(W), len(W) + 2)
        key = (k, W[:2])
        cnt[key] += 1
        ex.setdefault(key, W)
for k in sorted(cnt): print(k, cnt[k], ex[k])
