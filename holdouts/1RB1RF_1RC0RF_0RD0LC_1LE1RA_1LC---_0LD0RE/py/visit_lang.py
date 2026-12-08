"""Visits of the 1RB1RF pair on word tapes.

1. The word calculus: on half tapes made of 0110, 0010, 1100 (then blank) the visit function V of the machine is
   V(0110 W) = 0010 W, V(0010 W) = 0110 V(W), V(1100 W) = 1100 V(V(W)), V(blank) = 0110 blank.  Checked here by
   direct simulation on random word tapes, for both machines.
2. Closure: an 11-state automaton, read from the head outward, for the word tapes is closed under the seven visit
   rules of lean/Visit.lean (greatest fixpoint of the relation "every visit of a tape of state q ends in state p"),
   and every other window of up to 12 cells is impossible in it.

usage: python3 visit_lang.py"""
import random

def table(T):
    tr = {}
    for i, r in enumerate(T.split('_')):
        for b in range(2):
            s = r[3 * b:3 * b + 3]
            tr[(i, b)] = None if s[0] == '-' else (int(s[0]), 1 if s[1] == 'R' else -1, ord(s[2]) - 65)
    return tr

def visit(tr, s, maxsteps=10 ** 7):
    tape = bytearray(b'\x01\x01\x01' + bytes(int(c) for c in s) + bytes(4000)); p = 3; st = 1
    for _ in range(maxsteps):
        if p == 2:
            return 'ABCDEF'[st], ''.join('01'[x] for x in tape[3:]).rstrip('0')
        x = tr[(st, tape[p])]
        if x is None:
            return 'HALT', None
        tape[p] = x[0]; p += x[1]; st = x[2]
    return 'LONG', None

def calc(s):
    s = s.rstrip('0')
    if s == '':
        return '011'
    w, r = s[:4].ljust(4, '0'), s[4:]
    if w == '0110': return ('0010' + r).rstrip('0')
    if w == '0010': return ('0110' + calc(r)).rstrip('0')
    if w == '1100': return ('1100' + calc(calc(r))).rstrip('0')
    raise ValueError(w)

def windows(tr, Lmax=12):
    """Leaves of the window tree: the visit simulated on the window, a B entry past its end taken as a nested visit."""
    def run(w):
        cells = list(w); n = len(w); p = 0; st = 1; calls = 0
        for _ in range(10000):
            if p == -1: return ('exit', 'ABCDEF'[st], ''.join(map(str, cells)), calls)
            if p >= n: return ('need',)
            x = tr[(st, cells[p])]
            if x is None: return ('halt',)
            wb, d, ns = x; cells[p] = wb
            if d == 1 and ns == 1 and p + 1 == n:
                calls += 1; st = 2; p = n - 1; continue
            p += d; st = ns
        return ('loop',)
    out = {}
    def explore(w):
        r = run(w)
        if r[0] == 'need' and len(w) < Lmax:
            for b in (0, 1): explore(w + [b])
        else:
            out[''.join(map(str, w))] = r
    explore([])
    return out

GOOD = {'01': ('00', 0), '000': ('011', 0), '0010': ('0110', 1), '1100': ('1100', 2), '00110': ('01100', 1),
        '0011100': ('0110110', 1), '11011000110': ('11001100011', 0)}
# word tapes, read outward: 0 boundary, 1 "0", 2 "01", 3 "011", 4 "00", 5 "001", 6 "000", 7 "1", 8 "11", 9 "110", 10 dead
D = [[1, 7], [4, 2], [10, 3], [0, 10], [6, 5], [0, 10], [0, 10], [10, 8], [9, 10], [0, 10], [10, 10]]
ACC = {0, 1, 3, 4, 5, 6, 9}

def closed(D, ACC, leaves):
    n = len(D)
    def dl(q, s):
        for c in s: q = D[q][int(c)]
        return q
    dead = set()
    for q in range(n):
        seen = {q}; st = [q]
        while st:
            x = st.pop()
            for c in (0, 1):
                if D[x][c] not in seen: seen.add(D[x][c]); st.append(D[x][c])
        if not seen & ACC: dead.add(q)
    def inc(x, y):
        seen = {(x, y)}; st = [(x, y)]
        while st:
            a, b = st.pop()
            if a in ACC and b not in ACC: return False
            for c in (0, 1):
                z = (D[a][c], D[b][c])
                if z not in seen: seen.add(z); st.append(z)
        return True
    bad = [w for w in leaves if w not in GOOD]
    Cl = {(q, p) for q in range(n) for p in range(n)}
    def ok(q, p):
        if q in dead: return True
        if any(dl(q, w) not in dead for w in bad): return False
        for w, (w2, k) in GOOD.items():
            a, b = dl(q, w), dl(p, w2)
            if a in dead: continue
            if k == 0 and not inc(a, b): return False
            if k == 1 and (a, b) not in Cl: return False
            if k == 2 and not any((a, r) in Cl and (r, b) in Cl for r in range(n)): return False
        return True
    ch = True
    while ch:
        ch = False
        for x in list(Cl):
            if not ok(*x): Cl.discard(x); ch = True
    return (0, 0) in Cl

if __name__ == '__main__':
    random.seed(0)
    for T in ['1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE', '1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE']:
        tr = table(T)
        for _ in range(500):
            s = ''.join(random.choice(['0110', '0010', '1100']) for _ in range(random.randint(0, 7)))
            e, o = visit(tr, s)
            assert e == 'C' and o == calc(s), (T, s, e, o)
        leaves = windows(tr)
        for w, (w2, k) in GOOD.items():
            assert leaves[w] == ('exit', 'C', w2, k), (w, leaves[w])
        print(T, 'word calculus: 500 random tapes agree;', 'closed automaton:', closed(D, ACC, leaves))
