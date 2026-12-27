"""1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF: closure test at the level of runs.  It does not close.

Abstract tapes are cells, but every run of more than K ones left of the block is one token "K+1 or more, even"
or "... odd" (F crosses it in one move, B and D walk back through it by parity, anything else takes one cell
off it), the block is a bound with parity as in closure.py, and `*` is a list of runs separated by single 0s
whose every N consecutive run classes (1..K exact, E, O, and ^ for the left end of the tape) are in a set the
search collects when it stops writing a run out.  W clean runs are kept written out on each side of the head
and PU before the block; trips to the left are explored apart from the right end ([zone]).  The steps are plain
machine steps, so nothing rests on the move table.

    python3 closure_runs.py [K [N [W [PU [M0 [max tapes [lines of the failing path]]]]]]]

K = 4 and K = 6 with N = 3, W = 2, PU = 2 pass 1,500,000 abstract tapes in the first round, and by then the
pattern set holds every possible triple of run classes (216 of 216, 512 of 512): the learned left part has
become "any runs", which closure.py already shows is too weak.  Overapproximated tapes feed their own patterns
back into the set.
"""
import sys
from collections import deque
M = "1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF"
T = {}
for i, s in enumerate(M.split('_')):
    for b in (0, 1):
        x = s[3 * b:3 * b + 3]
        T['ABCDEF'[i], b] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, x[2])
class Fail(Exception): pass
S = set(); PS = set(); SS = set(); ZONES = set(); changed = [False]
P = {}
def isT(t): return isinstance(t, tuple)
def one(t): return t == 1 or isT(t)
def add_gram(g):
    if g not in S:
        S.add(g); changed[0] = True
        for i in range(1, len(g) + 1): PS.add(g[:i]); SS.add(g[-i:])
def gen(par):
    K = P['K']; return ('T', K + 1 if (K + 1) % 2 == par else K + 2, par)
def mat(u):
    if u == 'E': return [gen(0)]
    if u == 'O': return [gen(1)]
    return [1] * u
def cls(toks, a, b):
    """class of the unit toks[a:b]"""
    par = 0; long = False
    for t in toks[a:b]:
        if isT(t): long = True; par += t[2]
        else: par += 1
    if long: return 'EO'[par % 2]
    return b - a

def enter(toks, i, d, q):
    t = toks[i]
    if t in (0, 1): return [(toks, i, q)]
    if t == 'L': return [(toks[:i + 1] + [0] + toks[i + 1:], i + 1, q)]
    if t == 'R': return [(toks[:i] + [0] + toks[i:], i, q)]
    if not isT(t): raise Fail('internal: head met ' + str(t))
    kind, m, par = t
    if d > 0 and q == 'F': return enter(toks, i + 1, d, q)
    if d < 0 and q in 'BD': return enter(toks, i - 1, d, q if par == 0 else ('D' if q == 'B' else 'B'))
    if kind == 'B':
        if m - 1 < P['MMIN']: raise Fail('block too small')
        rest = [[('B', m - 1, 1 - par)]]
    else:
        K = P['K']
        rest = [[('T', K + 1, 1 - par)]] if m == K + 2 else [[1] * K, [('T', K + 2, 1 - par)]]
    out = []
    for r in rest:
        if d > 0: out.append((toks[:i] + [1] + r + toks[i + 1:], i, q))
        else: out.append((toks[:i] + r + [1] + toks[i + 1:], i + len(r), q))
    return out

def compress(toks, h):
    K = P['K']; out = []; nh = None; i = 0; n = len(toks); passed = not any(isT(t) and t[0] == 'B' for t in toks) and 'Z' not in toks and False
    while i < n:
        if i == h or not one(toks[i]):
            if i == h: nh = len(out)
            out.append(toks[i]); i += 1; continue
        j = i
        while j < n and j != h and one(toks[j]): j += 1
        seg = toks[i:j]; e = sum(1 for t in seg if t == 1); ts = [t for t in seg if isT(t)]
        mn = e + sum(t[1] for t in ts); par = (e + sum(t[2] for t in ts)) % 2
        if any(t[0] == 'B' for t in ts): out.append(('B', min(P['M0'], mn), par)); passed = True
        elif not passed and (ts or e >= K + 1): out.append(gen(par))
        else: out += seg
        i = j
    return out, nh

def clean_left(toks, h):
    """clean units left of the head, nearest first: list of (class, a, b); status; index where parsing stopped"""
    i = h - 1
    while i >= 0 and one(toks[i]): i -= 1
    us = []
    while True:
        if toks[i] != 0: return us, ('L' if toks[i] == 'L' and us == [] else 'bad'), i
        t = toks[i - 1]
        if t == 'G': return us, 'G', i - 1
        if isT(t) and t[0] == 'B': return us, 'M', i - 1
        if not one(t): return us, ('bad' if t != 'L' else 'bad'), i - 1
        b = i; a = i - 1
        while one(toks[a - 1]) and not (isT(toks[a - 1]) and toks[a - 1][0] == 'B'): a -= 1
        us.append((cls(toks, a, b), a, b)); i = a - 1
        if toks[i] == 'L': return us, 'L', i
        if isT(toks[i]): return us, 'M', i

def clean_right(toks, h):
    i = h + 1; n = len(toks)
    while i < n and one(toks[i]): i += 1
    us = []
    while True:
        if i >= n or toks[i] != 0: return us, 'bad', i
        t = toks[i + 1] if i + 1 < n else None
        if t == 'G': return us, 'G', i + 1
        if isT(t) and t[0] == 'B': return us, 'M', i + 1
        if t is None or not one(t): return us, 'bad', i + 1
        a = i + 1; b = a
        while b < n and one(toks[b]) and not (isT(toks[b]) and toks[b][0] == 'B'): b += 1
        us.append((cls(toks, a, b), a, b)); i = b
        if i < n and isT(toks[i]): return us, 'bad', i

def zone_units(z):
    """classes of the clean units at the start of a zone (z starts with the gap)"""
    out = []; i = 0
    while i < len(z) and z[i] == 0 and i + 1 < len(z) and one(z[i + 1]) and not (isT(z[i + 1]) and z[i + 1][0] == 'B'):
        a = i + 1; b = a
        while b < len(z) and one(z[b]) and not (isT(z[b]) and z[b][0] == 'B'): b += 1
        out.append(cls(z, a, b)); i = b
    return out

def windows_ok(w, pos):
    n = P['N']
    for s in range(max(0, pos - n + 1), min(pos, len(w) - n) + 1):
        if tuple(w[s:s + n]) not in S: return False
    return True

CLASSES = None
def normalize(toks, h, q):
    n = P['N']; Wu = P['W']; PU = P['PU']
    toks, h = compress(list(toks), h)
    work = [(toks, h)]; done = []
    while work:
        toks, h = work.pop()
        L, st, gi = clean_left(toks, h)
        if st == 'G' and len(L) < Wu:
            x = [u[0] for u in reversed(L)][:n - 1]
            for u in CLASSES:
                if tuple([u] + x) in PS:
                    m = mat(u)
                    work.append((toks[:gi + 1] + [0] + m + toks[gi + 1:], h + 1 + len(m)))
                    if windows_ok(['^'] * (n - 1) + [u] + x, n - 1): work.append((toks[:gi] + m + toks[gi + 1:], h + len(m) - 1))
            continue
        R, sr, gj = clean_right(toks, h)
        if sr == 'G' and len(R) < Wu:
            x = [u[0] for u in R][-(n - 1):]
            for u in CLASSES:
                if tuple(x + [u]) in SS:
                    m = mat(u)
                    work.append((toks[:gj] + m + [0] + toks[gj:], h))
                    if toks[gj + 1] == 'Z':
                        for z in ZONES:
                            if windows_ok(x + [u] + zone_units(list(z)), len(x)): work.append((toks[:gj] + m + list(z), h))
            continue
        done.append((toks, h, L, st, gi, R, sr, gj))
    out = []
    for toks, h, L, st, gi, R, sr, gj in done:
        # zeros next to the left blank
        while len(toks) > 2 and toks[0] == 'L' and toks[1] == 0 and h > 2: del toks[1]; h -= 1
        L, st, gi = clean_left(toks, h); R, sr, gj = clean_right(toks, h)
        # forget on the right first (indices on the left stay valid)
        if sr == 'G' and len(R) > Wu:
            far = [u[0] for u in R]
            for s in range(0, len(far) - n + 1):
                if s + n > Wu: add_gram(tuple(far[s:s + n]))
            cut = R[Wu - 1][2]                      # keep up to the end of unit Wu-1
            toks = toks[:cut] + [0] + toks[gj:]
        elif sr == 'M' and len(R) > Wu + PU:
            far = [u[0] for u in R]; k = len(R)
            for s in range(0, k - n + 1):
                if s + n > Wu and s < k - PU: add_gram(tuple(far[s:s + n]))
            z = tuple(toks[R[k - PU][1] - 1:])
            if z not in ZONES: ZONES.add(z); changed[0] = True
            toks = toks[:R[Wu - 1][2]] + [0, 'G', 'Z']
        if st in ('G', 'L') and len(L) > Wu:
            far = [u[0] for u in reversed(L)]; nf = len(L) - Wu
            if st == 'L': far = ['^'] * (n - 1) + far; nf += n - 1; lo = 0
            for s in range(0, len(far) - n + 1):
                if s < nf and (st == 'G' or s + n > n - 1): add_gram(tuple(far[s:s + n]))
            a = L[Wu - 1][1]                        # start of the farthest kept unit
            new = ['L', 'G', 0]
            h = h - a + len(new); toks = new + toks[a:]
        out.append((tuple(toks), h, q))
    return out

def succ(cfg):
    toks, h, q = cfg
    toks = list(toks)
    tr = T[q, toks[h]]
    if tr is None: raise Fail('halt')
    w, d, q2 = tr
    toks[h] = w
    out = []
    for t2, h2, q3 in enter(toks, h + d, d, q2): out += normalize(t2, h2, q3)
    return out

def show(cfg):
    toks, h, q = cfg; s = []
    for k, t in enumerate(toks):
        x = {'L': '0^inf', 'R': '0^inf', 'G': '*', 'Z': '[zone]'}.get(t) if not isT(t) and t not in (0, 1) else None
        if x is None: x = ('[%s>=%d %s]' % ('block ' if t[0] == 'B' else '', t[1], 'even' if t[2] == 0 else 'odd')) if isT(t) else str(t)
        if k == h: x = q + '>' + x
        s.append(x)
    return ' '.join(s)

def start_config(minstep=200000):
    from collections import defaultdict
    t = defaultdict(int); p = 0; q = 'A'; n = 0; hi = 0; lo = 0
    while True:
        w, d, q2 = T[q, t[p]]; t[p] = w; p += d; q = q2; n += 1
        lo = min(lo, p); hi = max(hi, p)
        if n >= minstep and q == 'F' and t[p] == 1 and t[p - 1] == 0:
            cells = [t[k] for k in range(lo, hi + 1)]
            while cells[-1] == 0: cells.pop()
            if cells[-7:] == [0, 1, 0, 1, 1, 1, 1]:
                e = len(cells) - 7; s = e
                while cells[s - 1] == 1: s -= 1
                if p - lo == s and e - s >= P['M0']:
                    N = e - s
                    while cells[0] == 0: cells.pop(0); lo += 1
                    s = p - lo; e = s + N
                    toks = ['L'] + cells[:s] + [1, ('B', N - 1, (N - 1) % 2)] + cells[e:] + ['R']
                    return n, N, (toks, 1 + s, 'F')

def closure():
    n, N, (t0, h0, q0) = start_config()
    print('start: step', n, 'block', N, flush=True)
    seen = {}; order = []
    for c in normalize(t0, h0, q0): seen[c] = None; order.append(c)
    rounds = 0
    while True:
        rounds += 1; changed[0] = False; before = len(order); i = 0
        while i < len(order):
            c = order[i]; i += 1
            try: nxt = succ(c)
            except Fail as e:
                path = [c]
                while seen[path[-1]] is not None: path.append(seen[path[-1]])
                return str(e), len(seen), path[::-1], rounds
            for d in nxt:
                if d not in seen:
                    seen[d] = c; order.append(d)
                    if len(d[0]) > 400: return 'tape too long', len(seen), [d], rounds
            if len(order) > P['MAXSTATES']: return 'too many states', len(seen), [], rounds
        print('round', rounds, 'states', len(order), 'grams', len(S), 'zones', len(ZONES), flush=True)
        if not changed[0] and len(order) == before: return 'CLOSED', len(seen), order, rounds

if __name__ == '__main__':
    a = [int(x) for x in sys.argv[1:]] + [None] * 8
    P.update(K=a[0] or 6, N=a[1] or 3, W=a[2] or 3, PU=a[3] or 4, M0=a[4] or 10, MMIN=2, MAXSTATES=a[5] or 500000)
    CLASSES = list(range(1, P['K'] + 1)) + ['E', 'O']
    r, ns, path, rounds = closure()
    print(r, ns, 'rounds', rounds, 'grams', len(S), 'zones', len(ZONES))
    if r != 'CLOSED':
        for c in path[-(a[6] or 30):]: print(show(c))
