"""The run against lean/FarEnd.lean (far_0T1, far_01T): which overflows meet the hypotheses, and the conclusion.

    python3 py/budget/farend_check.py [EVENTS] > py/budget/results/farend_check.txt

For each overflow chain of py/budget/results/events_5.4e279.txt (top run k, then the rows from the far end):
the form (0 T 1 + a digit, or 0 1 T + two digits), k odd, and `slope F 1 <= 1` for the re-typed rows F in front of
the far multiplier (the computable check behind FarEnd.lean's `Lip`); then casc + fill to capacity + re-read
(py/transient/refill.py) and whether the next chain starts as the theorem says: top run k then 0 1 T, or top run
k + 2 then 0 T. Computed; the theorems are the Lean file.
"""
import os, sys, collections
here = os.path.dirname(os.path.abspath(__file__)); tr_dir = os.path.join(here, '..', 'transient')
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'results', 'events_5.4e279.txt')
sys.path.insert(0, tr_dir); sys.argv = [sys.argv[0], '0', '0']; os.environ.setdefault('PREOV', 'unused')
exec(open(os.path.join(tr_dir, 'refill.py')).read().split('res=collections.Counter()')[0])


def slope(F, d=1):
    for r in F:                     # nearest the head first, as FarEnd.lean's `slope`
        if r[0] in C.DIG: d = (d + 1) // 2
        elif r[0] == 'j': d = (d + 3) // 2
        else: d = 3 * d
    return d


res = collections.Counter(); ex = collections.defaultdict(list); total = 0
for line in open(path):
    f = line.split()
    if not f or f[0] != 'E': continue
    i, k, w = int(f[1]), int(f[2]), '' if f[7] == '-' else f[7]
    total += 1
    if w[:3] == '0T1' and len(w) >= 4 and w[3] in '01': base, K, name = 3, k, '0 T 1'
    elif w[:3] == '01T' and len(w) >= 5 and w[3] in '01' and w[4] in '01': base, K, name = 4, k + 1, '0 1 T'
    else:
        res[('other form', '', '')] += 1; ex[('other form', '', '')].append(i); continue
    rs = [('t1', None) if c == 'T' else ('t0', c == '1') for c in reversed(w)]
    rows = C.rows_of(C.casc(rs, k)[1]); nF = len(w) - base
    assert rows[nF] == ('t7', None)
    hyp = ('k odd' if k % 2 else 'k even') + (', slope <= 1' if slope(rows[:nF]) <= 1 else ', slope > 1')
    pw = ''.join(rr(C.pabsorb(rows, cap(rows)))[0])
    want = '1' * k + '01T' if name == '0 T 1' else '1' * (k + 2) + '0T'
    key = (name, hyp, 'next chain as the theorem says' if pw.startswith(want) else 'next chain differs')
    res[key] += 1; ex[key].append(i)
for key, v in sorted(res.items(), key=lambda x: -x[1]):
    print('%5d  %-10s %-22s %-32s e.g. %s' % ((v,) + key + (ex[key][:6],)))
ok = sum(v for (a, h, c), v in res.items() if h == 'k odd, slope <= 1')
bad = sum(v for (a, h, c), v in res.items() if h == 'k odd, slope <= 1' and c != 'next chain as the theorem says')
print('overflows: %d; hypotheses of far_0T1 / far_01T met at %d; conclusion fails at %d of those' % (total, ok, bad))
