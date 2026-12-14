# The engine end between overflows, and the top run across overflows (see README, "The chain comes back").
# Usage: PREOV=<preov file> python3 front.py front FIRST LAST   (classify next chain vs refilled chain)
# The next chain is cut at the head of the tape logged just before the overflow, which is mid-carry, not always at the
# engine: see c/engpos.c for the engine cell.
#        PREOV=<preov file> python3 front.py kt FIRST LAST      (top run k, 110 blocks t, rows, k - 4t - 2)
import sys, os, collections
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
mode, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
sys.argv = [sys.argv[0], '0', '0']
src = open(os.path.join(here, 'refill.py')).read().split('res=collections.Counter()')[0]
exec(src)
if mode == 'kt':
    for li in range(a, b):
        r = pre_of(li)
        ch = chain(r[1]) if r else None
        if ch:
            rs, k = ch; t = sum(1 for x in rs if x[0] == 't1')
            print(li, k, t, len(rs), k - 4 * t - 2)
    sys.exit()
cnt = collections.Counter(); ex = {}; prev = None
for li in range(a, b):
    cur = pre_of(li)
    if prev and cur:
        (lo0, pre0), (lo1, pre1) = prev, cur
        ch = chain(pre0)
        if ch:
            rs, k = ch; r = C.casc(rs, k)
            if r:
                m, o = r; rows = C.rows_of(o); cells = C.cells(C.pabsorb(rows, cap(rows)))
                n = min(len(cells), len(pre1)); j = 0
                while j < n and cells[j] == pre1[j]: j += 1
                d = len(pre1) - len(cells)
                if d < 0: kind = 'longer than the next chain as cut at the head'
                elif d > 2: kind = 'shorter than the next chain as cut at the head'
                elif d == 2 and j == len(cells): kind = 'refilled chain + one digit, exact'
                elif d == 2: kind = 'refilled chain + one digit, last %d cells differ' % (len(cells) - j)
                else: kind = 'same length'
                key = (o[0], kind); cnt[key] += 1; ex.setdefault(key, []).append(li)
    prev = cur
for key, v in sorted(cnt.items()): print('%5d  %-5s %s  e.g. %s' % (v, key[0], key[1], ex[key][:5]))
