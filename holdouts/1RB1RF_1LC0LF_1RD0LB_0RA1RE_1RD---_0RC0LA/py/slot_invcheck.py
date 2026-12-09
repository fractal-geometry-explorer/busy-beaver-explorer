"""Check the Lean invariant of FarEnd.step_inv on every B-right frame of the real run: (e, 3 nearest) in R, the
deep part (between them and the far part's last non-D group) nonempty and in D, far part in RF."""
import sys, collections
def cells(tokens):
    out = []
    for t in tokens:
        if '>' in t: break
        if '^' in t: c, k = t.split('^'); out.append(c * int(k))
        else: out.append(t)
    return ''.join(out)
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from group_pass import groups as pg
D = {(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3)}
T = lambda s: tuple(tuple(map(int, x.split('.'))) for x in s.split())
R = set()
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'slot_R.txt')):
    if '|' in l: e, w = l.strip().split('|'); R.add((int(e), T(w)))
RF = set(tuple(reversed(T(l))) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'slot_RF.txt')) if l.strip())
C = collections.Counter(); first = {}
for line in open(sys.argv[1]):
    if not line[:1].isdigit(): continue
    n = int(line.split()[0]); s = cells(line.split()[1:]); lead = len(s) - len(s.lstrip('1'))
    if lead % 2: s = '0' + s
    g = pg(s)
    if not g or g[-1][1] != 0: C['no end parse'] += 1; continue
    e = g[-1][0]; gs = list(reversed(g[:-1]))
    w, rest = tuple(gs[:3]), gs[3:]
    i = 0
    while i < len(rest) and rest[i] in D: i += 1
    d, fw = rest[:i], tuple(rest[i:])
    key = ('R' if (e, w) in R else 'notR') + '/' + ('RF' if fw in RF else 'notRF') + '/' + ('d' if d else 'd-empty')
    C[key] += 1; first.setdefault(key, n)
print(dict(C)); print('first step of each kind:', first)
