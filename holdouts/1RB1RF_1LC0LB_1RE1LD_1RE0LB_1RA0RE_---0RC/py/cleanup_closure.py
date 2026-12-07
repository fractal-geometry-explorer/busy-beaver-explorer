"""Clean-up closure for 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC (7 December 2026).

The block is a row of 4-cell words: 0110 = 0, 0010 = 1, 1110 = 2, 0000 = h.  An E-send: the head enters the first
word from the left in state E and the send ends when the head leaves the first word to the left.  This program
proves, by exhausting a finite set of abstract configurations, that E-sends on

     0^a  X  D           (X a materialized "front", D an arbitrary row of digits 0/1/2, then zeros forever)

never send the head back in a state other than B or D, and that once D is all zeros the front either vanishes
(clean) or becomes the travelling pair 2 1.

  python3 cleanup_closure.py
"""
from epochs import T
W = {'0': (0,1,1,0), '1': (0,0,1,0), '2': (1,1,1,0), 'h': (0,0,0,0)}
NAME = {v: k for k, v in W.items()}
def wname(w): return NAME.get(tuple(w), ''.join(map(str, w)))

def single(word, off, st):
    c = list(word); n = 0
    while 0 <= off < 4:
        tr = T[(st, c[off])]
        if tr is None: return None
        a, mv, nx = tr; c[off] = a; off += mv; st = nx; n += 1
        assert n < 1000
    return tuple(c), (1 if off >= 4 else -1), st

def zero_rules():
    """crossing zero words: E rightwards turns 0110 into 1101 and stays E; B or D leftwards turns 1101 back into
    0110 and leaves in B.  So leading zero words in front of X are crossed and restored (odo.c's skip)."""
    assert single(W['0'], 0, 4) == ((1,1,0,1), 1, 4)
    for st in (1, 3): assert single((1,1,0,1), 3, st) == (W['0'], -1, 1)
    return True

def esend(X, more):
    """X: tuple of words (front). more: 'any' (D arbitrary digits) or 'zero' (zeros forever).
    Returns list of (newX, consumed) outcomes; branches on each digit of D that the head reads."""
    out = []
    def run(tape, pos, off, st, consumed, last=None, reps=0):
        # tape: list of words (materialized), head in word pos at offset off
        while True:
            if pos < 0:
                if st not in (1, 3): raise Exception('head returns in state %s' % 'ABCDEF'[st])
                out.append((tuple(tape), consumed)); return
            if pos >= len(tape):
                # read the next word of D
                if more == 'zero' or consumed is None:
                    choices = ['0']
                elif st == 4 and all(tuple(w) == (1,1,0,1) for w in tape):
                    # only crossed zeros so far: a further zero digit is the same configuration (leading zeros are
                    # transparent), so the first nonzero digit of D decides
                    choices = ['1', '2']
                else:
                    choices = ['0', '1', '2']
                if len(tape) > 60: raise Exception('the head runs right without end: state %s, words %s' % ('ABCDEF'[st], ' '.join(wname(w) for w in tape)))
                for d in choices:
                    uni = d == '2' and single(W['2'], 0, st)[1:] == (1, st)
                    r2 = reps + 1 if (uni and last == st) else (1 if uni else 0)
                    if r2 > 4:
                        # a 5th 2 crossed uniformly in the same carry state: 2^k for k >= 5 differs from k = 4 only
                        # by more internal zero words after the return, and cap() cuts internal zero runs to 3
                        continue
                    run(list(tape) + [W[d]], pos, off, st, (consumed or 0) + 1 if more == 'any' else None,
                        st if uni else None, r2)
                return
            if off == 0 and pos >= 3 and all(tuple(w) == W['0'] for w in tape[pos-3:pos]) and \
                    any(tuple(w) not in (W['0'], (1,1,0,1)) for w in tape[:pos-3]):
                raise Exception('the head crosses an internal run of zeros rightwards (zero-run capping unsound)')
            r = single(tape[pos], off, st)
            if r is None: raise Exception('halt inside the block')
            w2, side, st = r
            tape = list(tape); tape[pos] = w2
            pos += side; off = 0 if side == 1 else 3
    run(list(X), 0, 0, 4, 0 if more == 'any' else None)
    return out

def cap(Y):
    """leading zeros dropped; internal runs of more than 3 zero words cut to 3"""
    Y = list(Y)
    while Y and tuple(Y[0]) == W['0']: Y.pop(0)
    out = []; run = 0
    for w in Y:
        if tuple(w) == W['0']:
            run += 1
            if run > 3: continue
        else: run = 0
        out.append(tuple(w))
    return tuple(out)

def norm(X):
    X = list(X)
    k = 0
    while X and tuple(X[0]) == W['0']: X.pop(0); k += 1
    while X and tuple(X[-1]) == W['0']: X.pop()   # trailing zeros belong to D's zeros... see note
    return tuple(tuple(w) for w in X), k

def asend_check(L=9):
    """A-sends: the head enters the first word in state A; on every digit string of length <= L followed by zeros
    it comes back in B or D with the number increased by 1 (no h words).  Carries over 2s: A crosses 1110 as 1101
    and stays in A; B/D cross 1101 leftwards back to 0110 in state B; so longer runs of 2s behave the same."""
    import itertools
    assert single(W['2'], 0, 0) == ((1,1,0,1), 1, 0)
    for st in (1, 3): assert single((1,1,0,1), 3, st) == (W['0'], -1, 1)
    n = 0
    for Ln in range(0, L + 1):
        for d in itertools.product('012', repeat=Ln):
            tape = [list(W[c]) for c in d] + [list(W['0'])] * 3
            pos = 0; off = 0; st = 0
            while 0 <= pos < len(tape):
                w2, side, st = single(tape[pos], off, st); tape[pos] = list(w2); pos += side; off = 0 if side == 1 else 3
            assert pos == -1 and st in (1, 3), d
            v = sum(int(c) * 3**i for i, c in enumerate(d)) + 1
            got = [NAME[tuple(w)] for w in tape]
            assert all(g in '012' for g in got) and sum(int(g) * 3**i for i, g in enumerate(got)) == v, (d, got)
            n += 1
    return n

def window_checks():
    """(1) for each of the 36 values of t, every A-send of the clean-up comes before the first E-send;
    (2) whenever a send returns into the window, cell 62 holds 1, so a return in B and in D act the same (0LB):
    the window's run never depends on the block (both checked over all window states reached in A-mode from the
    36 flips and in E-mode from the 18 starting phases, until the window is periodic)."""
    from epochs import epochs, Sim, GF, I0, T0
    cells = set(); sizes = {}
    def bounce(s, mode):
        pos = 0; st = 0 if mode == 'A' else 4; tp = s.tp
        while True:
            if pos >= len(tp) - 8: tp += bytearray(1024)
            w, mv, nx = T[(st, tp[pos])]; tp[pos] = w; q = pos + mv
            if pos == 63 and q == 62: cells.add(tp[62])
            if pos == 62 and q == 63: s.sends['A' if nx == 0 else 'E' if nx == 4 else 'other'] += 1
            pos = q; st = nx
            if q == -1: return
    ep = list(epochs(66)); ts = sorted(set(t for w, G, t, v in ep)); Gs = sorted(set(G for w, G, t, v in ep))
    for t in ts:
        s = Sim(GF, t, I0, '', 40); firstE = None; lastA = 0
        for i in range(800):
            a = dict(s.sends); bounce(s, 'A')
            if s.sends['A'] > a['A']: lastA = i
            if s.sends['E'] > a['E'] and firstE is None: firstE = i
        assert lastA < firstE and s.sends['other'] == 0
        sizes[t] = s.sends['A']
    for G in Gs:
        s = Sim(G, T0, I0, '', 40)
        for i in range(600): bounce(s, 'E')
    assert cells == {1}, cells
    return len(ts), len(Gs), sorted(set(sizes.values()))

if __name__ == '__main__':
    nt, nG, a = window_checks()
    print('window: %d values of t, %d E-mode phases; A-sends (%s in all) all before the first E-send; cell 62 = 1 at every return' % (nt, nG, '/'.join(map(str, a))))
    zero_rules()
    print('A-send = +1 on all %d digit strings up to 9 digits; carry runs over 2s are uniform' % asend_check())
    # Phase 1: D arbitrary.  The front X is whatever has been touched; untouched digits stay in D.
    # Trailing zero words of X are NOT dropped here (they are touched words); only leading zeros are.
    start = ()
    seen = {start}; todo = [start]; maxlen = 0
    while todo:
        X = todo.pop()
        for X2, consumed in esend(X, 'any'):
            Y = cap(X2)
            maxlen = max(maxlen, len(Y))
            if maxlen > 40: raise SystemExit('front grows: no finite closure')
            if Y not in seen: seen.add(Y); todo.append(Y)
    print('phase 1 (digits still to come): %d fronts, longest %d words; every send returns in B or D' % (len(seen), maxlen))
    # Phase 2: D all zeros from now on. Follow every front deterministically.
    fates = {}
    for X in seen:
        if not X: fates[X] = 'clean'; continue
        cur = X; path = []
        for step in range(200):
            outs = esend(cur, 'zero'); assert len(outs) == 1
            Y = list(cap(outs[0][0]))
            while Y and tuple(Y[-1]) == W['0']: Y.pop()
            Y = tuple(Y)
            if not Y: fates[X] = 'clean'; break
            if Y == cur and len(Y) == 2: fates[X] = 'travel ' + ''.join(wname(w) for w in Y); break
            cur = Y
        else: fates[X] = 'UNDECIDED'
    from collections import Counter
    print('phase 2 (only zeros left):', dict(Counter(fates.values())))
    print('fronts:', sorted(''.join(wname(w) for w in X) for X in seen))
