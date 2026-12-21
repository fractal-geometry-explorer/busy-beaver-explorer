import sys, itertools, re
sys.path.insert(0, '.')
import zonemap as Z
from collections import Counter
K = int(sys.argv[1])
shapes = Counter(); stacks = Counter()
def compress(s):
    return re.sub(r'(110){2,}', '(110)+', s)
def compressA(s):
    return re.sub(r'(011){2,}', '(011)+', s)
import re as _re
RX = r"(((0|10)?(110)*10|0)(110)*1|(0|10)?(110)*1)?"
bad = set()
for n in range(1, 9):
    for W in itertools.product((0, 1), repeat=n - 1):
        W = [1] + list(W)
        for b1, b2 in ((2, 14), (3, 14), (len(W) + 2, len(W) + 14), (2, 20), (5, 30)):
            z, a, b, m, o, q = ("L", list(W), [0] + [1, 1, 0] * b1, [1, 1, 0], [1, 1, 0] * b2 + [1], Z.A)
            a, b = a[::-1], b[::-1]
            for t in range(Z.fuel(len(W))):
                if z == 'R':
                    bt = b[::-1][1:]  # b.tail, nearest first
                    rest = ''.join(map(str, bt[K:]))
                    shapes[compress(rest)] += 1
                    if not _re.fullmatch(RX, rest): bad.add(compress(rest))
                    stacks[compressA(''.join(map(str, a[::-1])))] += 1
                if z == "L":
                    if not b:
                        r = Z.find(Z.RULES_R, q, m, a[:-6:-1]); k = len(r[1])
                        z, a, b, m, o = "R", a[len(a) - k:], o[::-1], r[3], a[len(a) - k - 1::-1] if len(a) > k else []
                    else:
                        w, d, q = Z.TAB[q][b[-1]]
                        if d > 0: b.pop(); a.append(w)
                        else: b[-1] = w; b.append(a.pop() if a else 0)
                else:
                    r = Z.find(Z.RULES_L, q, m, b[:-6:-1]) if not a else None
                    assert r is None
                    tr = Z.TAB[q][b[-1] if b else 0]
                    w, d, q = tr
                    if d > 0:
                        if b: b.pop()
                        a.append(w)
                    else:
                        if b: b[-1] = w
                        else: b.append(w)
                        b.append(a.pop())
                if q == Z.F and z == 'R' and m == [0, 1, 1] and Z.decode_j.pre(a, b) and Z.decode_j(z, a[::-1], b[::-1], m, o, q):
                    break
print('BAD', bad); print(len(shapes)); 
for s, c in sorted(shapes.items(), key=lambda x: -x[1])[:40]: print(c, s)
print('stacks', len(stacks))
for s, c in sorted(stacks.items(), key=lambda x: -x[1])[:30]: print(c, s)
