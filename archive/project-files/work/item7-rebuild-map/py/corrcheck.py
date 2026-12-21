"""Check the correspondence lemma of every family on random Corr states (Python, before writing Lean)."""
import sys, random, json, collections
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import wsim
from wsim import val
T = json.load(open('/home/user/work/steps.json'))

def walkAux(l, S, flag, borrow, k, p, d):
    """DeltaBound.walkAux; l list of (lo, hi) pairs; returns ('stop', i, b, delta) or ('state', S, flag, borrow, k, p, d, rest) after first term"""
    while True:
        if not l: return None
        x, rest = l[0], l[1:]
        pv = x[0] + 2 * x[1]
        v = (3 if pv == 0 else pv - 1) if borrow else pv
        if v == 3:
            borrow = borrow and pv == 0; k += 1; l = rest; continue
        if S == 'O':
            if v == 1:
                if not rest: return None
                y = rest[0]; b = y[0]
                return ('stop', p + k + 1, b, d * 2 ** (5 * (k + 1)) + (0 if b else 1) + 2 ** (5 * k + 5) * (3 * 2 ** (2 * k + 3) - 1))
            return ('term', 'O' if v == 0 else 'Q', flag if v == 0 else False, v == 0, 0, p + k + 1, d * 2 ** (5 * (k + 1)) + (3 * 2 ** (2 * k + 2) - 1) * 2 ** (5 * k + 5), rest)
        else:
            if flag: A = 2 ** (7 * k + 10) - 2 ** (5 * k + 7); B = 2 ** (7 * k + 11) - 2 ** (5 * k + 7) - 2
            else: A = 2 ** (7 * k + 9) - 3 * 2 ** (5 * k + 6); B = 2 ** (7 * k + 10) - 3 * 2 ** (5 * k + 6) - 2
            term = A if v == 0 else A + 10 if v == 2 else B
            return ('term', 'Q' if v == 0 else 'O', True if v == 0 else flag, True, 0, p + k + 1, d * 2 ** (5 * (k + 1)) + term, rest)

def pairsOf(bits):
    out = []
    for i in range(0, len(bits), 2):
        out.append((int(bits[i]), int(bits[i + 1]) if i + 1 < len(bits) else 0))
    return out

def inc(R):
    R = list(R); i = 0
    while i < len(R) and R[i]: R[i] = False; i += 1
    if i < len(R): R[i] = True
    return R
def dec(R):
    R = list(R); i = 0
    while i < len(R) and not R[i]: R[i] = True; i += 1
    if i < len(R): R[i] = False
    return R

def corr(n, S, h, X, lv, vv, R, mode, flag, borrow, p, d):
    """which class holds (or None)"""
    if vv > 2 ** lv: return None
    D = 2 ** lv - vv
    S = tuple(S)
    if S == (True,) and not h and mode == 'Q' and not flag and not borrow and X == inc(R) and len(X) == len(R) and lv == n + 5 * p and 8 * D == d + 16: return 'a'
    if S == (True, False, False) and h and mode == 'Q' and flag and borrow and X == R and lv + 1 == n + 5 * p and 16 * D == d + 32: return 'b'
    if S == (True, False, False, True) and mode == 'O' and R == [borrow] + X and lv == n + 5 * p + 1 and 4 * D == d + (12 if h else 14): return 'c'
    if S == (True, False, False, False) and mode == 'O' and borrow and R == [False] + X and lv == n + 5 * p + 1 and 4 * D == d + (8 if h else 10): return 'd'
    if S == (True, False, False, False) and h and mode == 'O' and not borrow and R == [True] + dec(X) and lv == n + 5 * p + 1 and 4 * D == d + 8: return 'e'
    return None

def make(cls, h, beta, X, n, p, d):
    """machine state and map state of class cls"""
    if cls == 'a': R = dec(X); return [True], False, X, n + 5 * p, None, R, 'Q', False, False, (d + 16)
    if cls == 'b': return [True, False, False], True, X, n + 5 * p - 1, None, list(X), 'Q', True, True, (d + 32)
    if cls == 'c': return [True, False, False, True], h, X, n + 5 * p + 1, None, [beta] + X, 'O', False, beta, (d + (12 if h else 14))
    if cls == 'd': return [True, False, False, False], h, X, n + 5 * p + 1, None, [False] + X, 'O', False, True, (d + (8 if h else 10))
    if cls == 'e': return [True, False, False, False], True, X, n + 5 * p + 1, None, [True] + dec(X), 'O', False, False, (d + 8)

CLS = {('1', 0): [('a', None)], ('001', 1): [('b', None)], ('1001', 0): [('c', False), ('c', True)],
       ('1001', 1): [('c', False), ('c', True)], ('0001', 0): [('d', None)], ('0001', 1): [('d', None), ('e', None)]}
mul = {'a': 8, 'b': 16, 'c': 4, 'd': 4, 'e': 4}

def check(trials=300, L=40):
    res = collections.defaultdict(collections.Counter)
    random.seed(11)
    for (sufs, h), classes in CLS.items():
        suf = [c == '1' for c in reversed(sufs)]
        for cls, beta in classes:
            for _ in range(trials):
                X = [random.random() < 0.5 for _ in range(L)]
                # bias: long runs
                if random.random() < 0.5:
                    a = random.randrange(0, 12); X[:a] = [random.random() < 0.5] * a
                p = random.randrange(0, 6); n = L + 2 * p + random.randrange(0, 3)
                d = 0 if p == 0 else random.randrange(0, 2 ** (7 * p + 4))
                S, hh, X, lv, _, R, mode, flag, borrow, Dm = make(cls, h, beta, X, n, p, d)
                if Dm % mul[cls]: d += mul[cls] - Dm % mul[cls]; Dm += mul[cls] - Dm % mul[cls]
                if p == 0 and d: continue
                D = Dm // mul[cls]; vv = 2 ** lv - D
                if vv < 0: continue
                assert corr(n, S, hh, X, lv, vv, R, mode, flag, borrow, p, d) == cls, (cls, beta)
                tr = []
                o = wsim.step1(S, hh, X, lv, vv, tr)
                if not isinstance(o, tuple) or len(o) != 5 or isinstance(o[0], str): res[(cls, sufs, h, beta)]['nofire:' + str(o)[:30]] += 1; continue
                name = tr[0][0][5:]
                S1, h1, X1, lv1, vv1 = o
                # map: run terms until consumed digits match
                st = ('term', mode, flag, borrow, 0, p, d, pairsOf(R))
                consumed_m = len(X) - len(X1)
                if not S1:
                    w = walkAux(pairsOf(R), mode, flag, borrow, 0, p, d)
                    while w and w[0] == 'term': w = walkAux(w[7], *w[1:7])
                    ok = w and w[0] == 'stop' and bool(w[2]) == h1 and lv1 == n + 5 * w[1] + 3 and vv1 == 2 ** lv1 - w[3] and X1 == R[2 * (w[1] - p) + 1:]
                    res[(cls, sufs, h, beta)][(name, 'STOP ok' if ok else 'STOP BAD')] += 1
                    continue
                # tick
                assert S1[0] is False
                S1 = [True] + S1[1:]; vv1 -= 1
                # advance the map term by term until a matching class is found
                w = st; found = None
                for _ in range(4):
                    w = walkAux(w[7], *w[1:7])
                    if not w or w[0] != 'term': break
                    c2 = corr(n, S1, h1, X1, lv1, vv1, w[7] and [b for pr in w[7] for b in pr][:len(w[7]) * 2], w[1], w[2], w[3], w[5], w[6])
                    # R' as bits: pairs back to bits (length may be odd: use X1-derived length)
                    bits = [bool(b) for pr in w[7] for b in pr]
                    for Rb in (bits, bits[:-1]):
                        c2 = corr(n, S1, h1, X1, lv1, vv1, Rb, w[1], w[2], w[3], w[5], w[6])
                        if c2: found = c2; break
                    if found: break
                res[(cls, sufs, h, beta)][(name, found or 'NONE')] += 1
    for k, v in sorted(res.items(), key=str): print(k, dict(v))
check(int(sys.argv[1]) if len(sys.argv) > 1 else 300)
