"""1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF: closure test for the block at the right end.  It does NOT close.

Abstract tapes: blank, `*` (any word that starts and ends with 1 and has no 00), cells written out near the
head (W cells each side) and left of the block (P cells), the block as `1^N, N >= m, N even/odd`, and
everything right of the block written out.  F crosses the block in one move, B and D walk back through it by
parity; any other entry takes one cell off the bound.  The start is the real run at its first wall visit after
step 200,000.  The search stops with "block too small" when the bound reaches MMIN: a path on which the
block loses cell after cell with no wall visit in between.  That is not an artifact of the abstraction alone:
`visit_loss.py` finds real small tapes without 00 on which one visit costs up to 9 cells.

    python3 closure.py [M0 [W [P [lines of the failing path]]]]     (defaults 12 3 6 40; 1 s)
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

def isB(t): return isinstance(t, tuple)

def enter(toks, i, d, q, P):
    """Head arrives at token index i moving in direction d in state q.  Returns list of (toks, head, q)."""
    t = toks[i]
    if t in (0, 1): return [(toks, i, q)]
    if t == 'L': return [(toks[:i + 1] + [0] + toks[i + 1:], i + 1, q)]
    if t == 'R': return [(toks[:i] + [0] + toks[i:], i, q)]
    if t == 'G':
        if d < 0:
            return [(toks[:i] + e + toks[i + 1:], i + len(e) - 1, q) for e in ([1], ['G', 1], ['G', 0, 1])]
        return [(toks[:i] + e + toks[i + 1:], i, q) for e in ([1], [1, 'G'], [1, 0, 'G'])]
    _, m, par = t
    if d > 0 and q == 'F': return enter(toks, i + 1, d, q, P)
    if d < 0 and q in 'BD':
        q2 = q if par == 0 else ('D' if q == 'B' else 'B')
        return enter(toks, i - 1, d, q2, P)
    if m - 1 < P['MMIN']: raise Fail('block too small')
    nb = ('B', m - 1, 1 - par)
    if d > 0: return [(toks[:i] + [1, nb] + toks[i + 1:], i, q)]
    return [(toks[:i] + [nb, 1] + toks[i + 1:], i + 1, q)]

def normalize(toks, h, q, P):
    toks = list(toks)
    # absorb 1s next to the block
    while True:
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
    b = next(k for k, t in enumerate(toks) if isB(t))
    _, m, par = toks[b]
    if m > P['M0']: toks[b] = ('B', P['M0'] - ((P['M0'] - par) % 2) if P.get('KEEPPAR') else P['M0'], par)
    W = P['W']
    keep = [False] * len(toks)
    for k in range(len(toks)):
        if abs(k - h) <= W or k >= b: keep[k] = True
    k = b - 1; c = 0
    while k >= 0 and toks[k] in (0, 1) and c < P['P']:
        keep[k] = True; k -= 1; c += 1
    # zeros next to the blank ends
    out = []; hh = None; i = 0; n = len(toks)
    new = []; newkeep = []; idx = []
    for k in range(n):
        if not keep[k] and toks[k] == 0 and new and new[-1] == 'L': continue
        new.append(toks[k]); newkeep.append(keep[k]); idx.append(k)
    h = idx.index(h); toks = new; keep = newkeep; n = len(toks)
    # forget
    res = []; k = 0
    while k < n:
        if keep[k] or toks[k] in ('L', 'R') or isB(toks[k]):
            if k == h: hh = len(res)
            res.append(toks[k]); k += 1; continue
        j = k
        while j < n and not keep[j] and toks[j] in (0, 1, 'G'): j += 1
        seg = toks[k:j]
        # split at 00
        a = 0
        while a < len(seg):
            e = a
            while e + 1 < len(seg) and not (seg[e] == 0 and seg[e + 1] == 0): e += 1
            piece = seg[a:e + 1]
            f = 0
            while f < len(piece) and piece[f] == 0: f += 1
            g = len(piece)
            while g > f and piece[g - 1] == 0: g -= 1
            res += piece[:f] + (['G'] if g > f else []) + piece[g:]
            a = e + 1
        k = j
    assert hh is not None
    if len(res) > P['MAXLEN']: raise Fail('explicit part too long')
    return (tuple(res), hh, q)

def succ(cfg, P):
    toks, h, q = cfg
    toks = list(toks)
    tr = T[q, toks[h]]
    if tr is None: raise Fail('halt')
    w, d, q2 = tr
    toks[h] = w
    out = []
    for t2, h2, q3 in enter(toks, h + d, d, q2, P):
        # entering by index shift: enter() assumed index h+d in the *old* list; fine since it rebuilt lists itself
        out.append(normalize(t2, h2, q3, P))
    return out

def show(cfg):
    toks, h, q = cfg
    s = []
    for k, t in enumerate(toks):
        x = {'L': '0^inf', 'R': '0^inf', 'G': '*'}.get(t, None)
        if x is None: x = ('[1^>=%d %s]' % (t[1], 'even' if t[2] == 0 else 'odd')) if isB(t) else str(t)
        if k == h: x = q + '>' + x
        s.append(x)
    return ' '.join(s)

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
                    return n, N, normalize(toks, 1 + s, 'F', P)

def closure(P, verbose=True):
    n, N, c0 = start_config(P)
    if verbose: print('start: step', n, 'block', N, '|', show(c0))
    seen = {c0: None}; todo = deque([c0])
    while todo:
        c = todo.popleft()
        try:
            nxt = succ(c, P)
        except Fail as e:
            path = [c]
            while seen[path[-1]] is not None: path.append(seen[path[-1]])
            return str(e), len(seen), path[::-1]
        for d in nxt:
            if d not in seen:
                seen[d] = c; todo.append(d)
                if len(seen) > P['MAXSTATES']: return 'too many states', len(seen), []
    return 'CLOSED', len(seen), list(seen)

if __name__ == '__main__':
    P = dict(M0=int(sys.argv[1]) if len(sys.argv) > 1 else 12, MMIN=2, W=int(sys.argv[2]) if len(sys.argv) > 2 else 3,
             P=int(sys.argv[3]) if len(sys.argv) > 3 else 6, MAXLEN=60, MAXSTATES=2000000)
    r, n, path = closure(P)
    print(r, n)
    if r != 'CLOSED':
        for c in path[-int(sys.argv[4]) if len(sys.argv) > 4 else -40:]: print(show(c))
