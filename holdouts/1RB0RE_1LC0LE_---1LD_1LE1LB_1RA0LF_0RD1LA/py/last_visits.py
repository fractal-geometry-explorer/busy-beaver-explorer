"""Do the starts of the visits before a halt also occur behind a big front number?   last_visits.py gh1 gh2 ...  (files of ../c/last_visits.cpp)"""
import collections
import sys


def blocks(t, d):
    """the beginning of the list up to and with the d-th number behind 0 0"""
    n = 0
    for i in range(2, len(t)):
        if t[i - 1] == t[i - 2] == '0' and t[i] != '0':
            n += 1
            if n == d:
                return ' '.join(t[:i + 1])
    return ' '.join(t)


big, halt, after8 = [set(), set()], collections.defaultdict(set), [collections.Counter(), collections.Counter()]
for name in sys.argv[1:]:
    for line in open(name):
        kind, n, *t = line.split()
        if kind == 'G':
            for d in (0, 1):
                big[d].add(blocks(t, d + 1))
        else:
            halt[int(n)].add((blocks(t, 1), blocks(t, 2)))
        if t[:5] == ['6^1', '4', '0', '0', '8'] and len(t) > 5 and (kind == 'G' or n == '1'):
            after8[kind == 'H'][t[5]] += 1
print('visits before the halt: different beginnings up to the first number behind 0 0, of these also behind a big front; the same up to the second')
for n in range(1, 9):
    a, b = {x[0] for x in halt[n]}, {x[1] for x in halt[n]}
    print(n, len(a), len(a & big[0]), '', len(b), len(b & big[1]))
print('behind 6 4 | 8:  big front', dict(after8[0]), ' last visit before a halt', dict(after8[1]))
