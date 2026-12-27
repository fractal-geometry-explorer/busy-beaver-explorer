"""1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF: closure test with a learned left part.  Not conclusive.

Like closure.py, but `*` is no longer any word without 00: it is any word all of whose N-cell patterns
(together with the cells next to it) are in a set that the search itself collects each time it stops writing
a cell out.  The trips of the head to the left are explored once, apart from the right end ([zone]), and the
two are put together where they meet.  Rounds repeat until the pattern set and the set of right ends are stable.

    python3 closure_ngram.py [N [W [P [M0 [max tapes [lines of the failing path]]]]]]

N = 6 fails after 6 rounds and 1 minute (too coarse).  N = 12 and N = 14 pass 4,000,000 abstract tapes in the
first round without an answer; plain Python is too slow for them.  random_left.py suggests they would fail too.
"""
import sys
from collections import deque
from closure import T, Fail, isB, show
S = set(); PS = set(); SS = set(); changed = [False]; ZONES = set()

def add_gram(g, P):
    if g not in S:
        S.add(g); changed[0] = True
        for i in range(1, len(g) + 1): PS.add(g[:i]); SS.add(g[-i:])

def enter(toks, i, d, q, P):
    t = toks[i]
    if t in (0, 1): return (toks, i, q)
    if t == 'L': return (toks[:i + 1] + [0] + toks[i + 1:], i + 1, q)
    if t == 'R': return (toks[:i] + [0] + toks[i:], i, q)
    assert t != 'G', show((toks, i - d, q))
    _, m, par = t
    if d > 0 and q == 'F': return enter(toks, i + 1, d, q, P)
    if d < 0 and q in 'BD':
        return enter(toks, i - 1, d, q if par == 0 else ('D' if q == 'B' else 'B'), P)
    if m - 1 < P['MMIN']: raise Fail('block too small')
    nb = ('B', m - 1, 1 - par)
    if d > 0: return (toks[:i] + [1, nb] + toks[i + 1:], i, q)
    return (toks[:i] + [nb, 1] + toks[i + 1:], i + 1, q)

def ctx_right(toks, i, n):
    """up to n cells starting at token i going right"""
    out = []
    while len(out) < n and i < len(toks):
        t = toks[i]
        if t in (0, 1): out.append(t); i += 1
        elif t == 'R': out += [0] * (n - len(out))
        elif isB(t): out += [1] * min(t[1], n - len(out)); break
        else: break
    return out

def ctx_left(toks, i, n):
    """up to n cells ending at token i going left (returned left to right)"""
    out = []
    while len(out) < n and i >= 0:
        t = toks[i]
        if t in (0, 1): out.append(t); i -= 1
        elif t == 'L': out += [0] * (n - len(out))
        else: break
    return out[::-1]

def junction_ok(y, c, x, n):
    w = y + [c] + x; pos = len(y)
    for s in range(max(0, pos - n + 1), min(pos, len(w) - n) + 1):
        if tuple(w[s:s + n]) not in S: return False
    return True

def normalize(toks, h, q, P):
    n = P['N']; W = P['W']; PP = P['P']
    toks = list(toks)
    while any(isB(t) for t in toks):
        b = next(k for k, t in enumerate(toks) if isB(t))
        _, m, par = toks[b]
        if b + 1 < len(toks) and toks[b + 1] == 1 and h != b + 1:
            toks[b:b + 2] = [('B', m + 1, 1 - par)]
            if h > b: h -= 1
            continue
        if b > 0 and toks[b - 1] == 1 and h != b - 1:
            toks[b - 1:b + 1] = [('B', m + 1, 1 - par)]
            if h > b - 1: h -= 1
            continue
        break
    if any(isB(t) for t in toks):
        b = next(k for k, t in enumerate(toks) if isB(t)); _, m, par = toks[b]
        if m > P['M0']: toks[b] = ('B', P['M0'], par)
    work = [(toks, h)]; done = []
    while work:
        toks, h = work.pop()
        b = next((k for k, t in enumerate(toks) if isB(t)), None)
        g = None
        for k, t in enumerate(toks):
            if t == 'G' and (abs(k - h) <= W or (b is not None and 0 < b - k <= PP)): g = k; break
        if g is None: done.append((toks, h)); continue
        if g > h:
            x = ctx_left(toks, g - 1, n - 1)
            for c in (0, 1):
                if tuple(x + [c]) in SS:
                    work.append((toks[:g] + [c, 'G'] + toks[g + 1:], h))
                    if toks[g + 1] == 'Z':
                        for z in ZONES:
                            if junction_ok(x, c, ctx_right(list(z), 0, n - 1), n): work.append((toks[:g] + [c] + list(z), h))
                    else:
                        y = ctx_right(toks, g + 1, n - 1)
                        if junction_ok(x, c, y, n): work.append((toks[:g] + [c] + toks[g + 1:], h))
        else:
            x = ctx_right(toks, g + 1, n - 1)
            for c in (0, 1):
                if tuple([c] + x) in PS:
                    work.append((toks[:g] + ['G', c] + toks[g + 1:], h + 1 if h > g else h))
                    y = ctx_left(toks, g - 1, n - 1)
                    if junction_ok(y, c, x, n): work.append((toks[:g] + [c] + toks[g + 1:], h))
    out = []
    for toks, h in done:
        b = next((k for k, t in enumerate(toks) if isB(t)), None)
        N = len(toks)
        keep = [abs(k - h) <= W or (b is not None and k >= b - PP) or toks[k] == 'Z' for k in range(N)]
        # zeros next to the left blank
        while len(toks) > 1 and toks[1] == 0 and not keep[1]:
            del toks[1]; del keep[1]; h -= 1
        N = len(toks)
        def cell(k):
            if k <= 0: return 0
            if k >= N: return 0
            t = toks[k]
            if t in (0, 1): return t
            if t == 'R': return 0
            return None
        res = []; hh = None; k = 0
        while k < N:
            t = toks[k]
            if t in (0, 1) and not keep[k]:
                j = k
                while j < N and toks[j] in (0, 1) and not keep[j]: j += 1
                for s in range(k - n + 1, j):
                    w = []
                    for z in range(s, s + n):
                        c = cell(z)
                        if c is None: w = None; break
                        w.append(c)
                    if w is not None: add_gram(tuple(w), P)
                if not (res and res[-1] == 'G'): res.append('G')
                k = j; continue
            if k == h: hh = len(res)
            if t == 'G' and res and res[-1] == 'G': k += 1; continue
            res.append(t); k += 1
        b = next((k for k, t in enumerate(res) if isB(t)), None)
        if b is not None:
            g = next((k for k in range(hh + 1, b) if res[k] == 'G'), None)
            if g is not None:
                z = tuple(res[g + 1:])
                if z not in ZONES: ZONES.add(z); changed[0] = True
                res = res[:g + 1] + ['Z']
        out.append((tuple(res), hh, q))
    return out

def succ(cfg, P):
    toks, h, q = cfg
    toks = list(toks)
    tr = T[q, toks[h]]
    if tr is None: raise Fail('halt')
    w, d, q2 = tr
    toks[h] = w
    t2, h2, q3 = enter(toks, h + d, d, q2, P)
    return normalize(t2, h2, q3, P)

def start_config(P, minstep=200000):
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

def closure(P):
    n, N, (t0, h0, q0) = start_config(P)
    print('start: step', n, 'block', N, flush=True)
    rounds = 0
    while True:
        rounds += 1; changed[0] = False
        seen = {}; todo = deque()
        for c in normalize(t0, h0, q0, P): seen[c] = None; todo.append(c)
        while todo:
            c = todo.popleft()
            try:
                nxt = succ(c, P)
            except Fail as e:
                path = [c]
                while seen[path[-1]] is not None: path.append(seen[path[-1]])
                return str(e), len(seen), path[::-1], rounds
            for d in nxt:
                if d not in seen:
                    seen[d] = c; todo.append(d)
                    if len(seen) > P['MAXSTATES']: return 'too many states', len(seen), [], rounds
        print('round', rounds, 'states', len(seen), 'grams', len(S), 'zones', len(ZONES), flush=True)
        if not changed[0]: return 'CLOSED', len(seen), list(seen), rounds

if __name__ == '__main__':
    a = [int(x) for x in sys.argv[1:]] + [None] * 6
    P = dict(N=a[0] or 8, W=a[1] or (a[0] or 8), P=a[2] or (a[0] or 8), M0=a[3] or 10, MMIN=2, MAXSTATES=a[4] or 3000000)
    r, ns, path, rounds = closure(P)
    print(r, ns, 'rounds', rounds, 'grams', len(S))
    if r != 'CLOSED':
        for c in path[-(a[5] or 30):]: print(show(c))
