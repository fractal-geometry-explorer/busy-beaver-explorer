"""The chain at an overflow as a stack of counter levels, and the rule for the next one (README "The chain as
counter levels"; computed, checked against casc + refill + re-read, not proved).

    python3 py/budget/levels.py run [EVENTS]     the overflows of py/budget/results/events_5.4e279.txt
    python3 py/budget/levels.py random SEED N    random chains (levels of 0 to 8 digits, rooms up to 6)

Read from the far end, the chain (top run included) is cut by its blocks `110` into levels. A level is a binary
counter of d digits, lowest digit next to the block on its engine side; e is its room, 2^d - 1 - value. A block
passes 3 calls to the level behind it for each call it gets. The chain is the list (d_1, e_1), ..., (d_n, e_n),
far end first.

    m_j = 2^d_j * (m_(j-1) div 3) + e_j        calls level j and everything behind it still take (m_0 = 0)
    j_j = m_j mod 3                            what block j has left when the overflow's break reaches it

The break reaches block j answering D if the level in front of it has a digit; then j_j = 0 keeps D, 1 gives F,
2 gives C. A block directly behind another (a level of 0 digits) meets the F or C of the block before it:
j = 2 passes it on as C, j = 0 or 1 absorbs the overflow there (`scan`).

Overflow not absorbed (`predict`): every block moves one row toward the engine, except a block with j_j = 0, which
stays. So d'_1 = d_1 + 1 - [j_1 = 0], d'_j = d_j - [j_j = 0] + [j_(j-1) = 0], and the level at the engine loses a
digit unless the block behind it stays. The rooms at the next overflow come from filling to capacity: level j
starts at u_j = 2 (0 if j_j = 0); far end first, c_j = (2^d'_j (c_(j-1) + 1) - 1 - u_j) div 3 is the most block j
may pass; then, engine end first, each level takes all it can (`fill`).

Overflow absorbed at block a: the levels on both sides of the empty level and the two blocks become one level of
d_(a-1) + d_(a+1) + 1 digits (plus the digit level a - 1 gains if the block behind it stays); the levels behind
move as above, the levels in front keep their sizes. Only the sizes are predicted in this case.
"""
import os, sys, random, collections
here = os.path.dirname(os.path.abspath(__file__)); tr_dir = os.path.join(here, '..', 'transient')
args = sys.argv[1:]
sys.path.insert(0, tr_dir); sys.argv = [sys.argv[0], '0', '0']; os.environ.setdefault('PREOV', 'unused')
exec(open(os.path.join(tr_dir, 'refill.py')).read().split('res=collections.Counter()')[0])


def levels(k, w):
    out = []
    for seg in ('1' * k + w).split('T'):
        d = len(seg); u = sum((c == '1') << i for i, c in enumerate(reversed(seg)))
        out.append((d, (1 << d) - 1 - u))
    return out


def word(lv):
    s = 'T'.join(format((1 << d) - 1 - e, '0%db' % d) if d else '' for d, e in lv)
    k = min(len(s) - len(s.lstrip('1')), lv[0][0])
    return k, s[k:]


def machine_next(k, w):
    """casc + fill to capacity + re-read (the ports of lean/Ovf.lean and lean/Reread.lean)."""
    r = C.casc([('t1', None) if c == 'T' else ('t0', c == '1') for c in reversed(w)], k)
    if r is None: return None
    rows = C.rows_of(r[1]); pw = ''.join(rr(C.pabsorb(rows, cap(rows)))[0])
    k2 = len(pw) - len(pw.lstrip('1'))
    return r[1][0] + (r[1][1] if r[1][0] == 'brk' else ''), levels(k2, pw[k2:])


def scan(lv):
    """j of every block, and the block that absorbs the overflow (None if it reaches the engine)."""
    mi = 0; js = []
    for d, e in lv:
        m = (mi << d) + e; js.append(m % 3); mi = m // 3
    st = 'D'
    for i in range(len(lv) - 1):
        if i > 0 and lv[i][0] > 0: st = 'D'
        if st == 'D': st = 'DFC'[js[i]]
        elif js[i] == 2: st = 'C'
        else: return js, i
    return js, None


def fill(ds, u0):
    n = len(ds); c = 0
    for j in range(n - 1): c = ((1 << ds[j]) * (c + 1) - 1 - u0[j]) // 3
    tot = (1 << ds[n - 1]) * (c + 1) - 1
    out = [None] * n
    for j in range(n - 1, -1, -1):
        if j < n - 1: tot = u0[j] + 3 * cin
        out[j] = (ds[j], (1 << ds[j]) - 1 - (tot & ((1 << ds[j]) - 1))); cin = tot >> ds[j]
    return out


def predict(lv):
    """('brk', next levels) or ('abs', next sizes)."""
    n = len(lv); js, a = scan(lv)
    if n == 1: return 'brk', [(lv[0][0], 0)]
    if a is None:
        ds = [lv[0][0] + 1 - (js[0] == 0)] + [lv[j][0] - (js[j] == 0) + (js[j - 1] == 0) for j in range(1, n - 1)] \
            + [lv[n - 1][0] - 1 + (js[n - 2] == 0)]
        if min(ds) < 0: return 'brk', None
        return 'brk', fill(ds, [2 if js[j] else 0 for j in range(n - 1)] + [0])
    ds = [lv[0][0] + 1 - (js[0] == 0)] + [lv[j][0] - (js[j] == 0) + (js[j - 1] == 0) for j in range(1, a)]
    ds[a - 1] = lv[a - 1][0] + (1 if a == 1 else (js[a - 2] == 0)) + lv[a + 1][0] + 1
    return 'abs', ds + [lv[j][0] for j in range(a + 2, n)]


def check(lv, k, w, res, ex, tag):
    r = machine_next(k, w)
    if r is None:
        res[('casc has no result',)] += 1; return
    kind, lv2 = r
    pk, pr = predict(lv)
    if lv[-1][0] == 0 and kind in ('brkF', 'brkC'): key = ('chain ends in a block (not predicted)',)
    elif (kind == 'abs') != (pk == 'abs'): key = (kind, 'absorbed / not absorbed predicted wrongly')
    elif kind == 'abs': key = ('absorbed', 'sizes as predicted' if pr == [x[0] for x in lv2] else 'sizes differ')
    else: key = ('not absorbed', 'sizes and rooms as predicted' if pr == lv2 else 'differs')
    res[key] += 1; ex[key].append(tag)


res = collections.Counter(); ex = collections.defaultdict(list)
if args[0] == 'run':
    path = args[1] if len(args) > 1 else os.path.join(here, 'results', 'events_5.4e279.txt')
    nlev = []; stay = moved = 0
    for line in open(path):
        f = line.split()
        if not f or f[0] != 'E': continue
        k, w = int(f[2]), '' if f[7] == '-' else f[7]
        lv = levels(k, w); nlev.append(len(lv)); js, a = scan(lv)
        if a is None: stay += sum(j == 0 for j in js[:-1]); moved += sum(j != 0 for j in js[:-1])
        check(lv, k, w, res, ex, int(f[1]))
    for key, v in sorted(res.items(), key=lambda x: -x[1]): print('%5d  %s  e.g. %s' % (v, ' / '.join(key), ex[key][:6]))
    print('levels per chain: 1 to %d; blocks at overflows that reach the engine: %d move a row, %d stay' % (max(nlev), moved, stay))
else:
    rng = random.Random(int(args[1])); skip = 0
    for t in range(int(args[2])):
        lv = [(rng.randint(20, 30), rng.choice([1, 2, 1, 2, 0, 4, 5]))]
        for j in range(rng.randint(1, 7)):
            d = rng.choice([0, 1, 1, 2, 2, 3, 4, 5, 8]); lv.append((d, rng.randint(0, min(6, (1 << d) - 1))))
        k, w = word(lv)
        if 'TTT' in w or levels(k, w) != lv: skip += 1; continue
        check(lv, k, w, res, ex, t)
    for key, v in sorted(res.items(), key=lambda x: -x[1]): print('%6d  %s' % (v, ' / '.join(key)))
    print('chains: %d (%d more skipped: three blocks in a row, or a top level that is not a run of ones)' % (sum(res.values()), skip))
