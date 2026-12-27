"""The list model, one visit of the left end at a time: a jump from one move of the first wall to the next.

    python3 py/odometer/visits.py 1000 5000      compare with the exact macro at 1000 visits, then follow the run to visit 5000

List: left end L, first block n1, walls (r, d), R[i] for every inner block (R = 3P of listmodel.py), c for the last block, phase phi.
Visits are counted from step 59,567 (8 visits fewer than in the README's tables, 7 after the run-out of visit 44/45)."""
import os, re, sys, time
G = {1: (0, -2, -3, -4), 2: (0, -2, -3, -5)}      # what the digit of the wall on the left takes from a block
H = {1: (0, 1, -1, -1), 2: (0, 0, -1, -1)}        # the same for the wall on the right
kind = lambda r: 1 if r == 1 else 2


class RunOut(Exception):
    """a block with R not a multiple of 6 runs out between two walls (not covered by the model)"""


class Visits:
    def __init__(s, L='', n1=1, r=(2, 1), d=(0, 0), R=(78,), c=72, phi=1):
        s.L, s.n1, s.r, s.d, s.R, s.c, s.phi, s.vis = L, n1, list(r), list(d), list(R), c, phi, 0

    def state(s):
        return s.L, s.n1, s.r, s.d, s.R, s.c, s.phi

    def lengths(s):
        r, d = s.r, s.d
        return [s.n1] + [x + G[kind(r[i])][d[i]] + H[kind(r[i + 1])][d[i + 1]] for i, x in enumerate(s.R)]

    def merges(s):
        i = 0
        while i < len(s.R):
            if s.R[i] == 0:
                assert s.d[i] == 0 == s.d[i + 1]
                s.r[i] += s.r.pop(i + 1); s.d.pop(i + 1); s.R.pop(i)
            else:
                i += 1

    def jump(s):
        """advance until all digits after the first are 3, merging walls on the way"""
        while len(s.r) > 1:
            k = len(s.r); q = [0] * k                      # q[i]: digits 1..i as a base-4 number
            for i in range(1, k): q[i] = 4 * q[i - 1] + s.d[i]
            best = None                                    # first run-out: digits 1..i-1 have value a, the rest are 0
            for i in range(1, k - 1):
                w = s.R[i] // 6
                if w <= 4 ** (i - 1) - 1 - q[i - 1]:
                    a = q[i - 1] + w
                    if best is None or a << (2 * (best[1] - 1)) < best[0] << (2 * (i - 1)): best = (a, i)
            v = (4 ** (k - 1) - 1) if best is None else best[0] << (2 * (k - best[1]))
            for i in range(1, k - 1): s.R[i] -= 6 * ((v >> (2 * (k - i))) - q[i - 1])
            s.c += 6 * ((v >> 2) - q[k - 2])
            for i in range(k - 1, 0, -1): s.d[i] = v & 3; v >>= 2
            if best is None: return
            if s.R[best[1]]: raise RunOut(s.vis, best[1], s.R[best[1]])
            s.merges()

    def move(s):
        """the move of the first wall, or the visit; True if the head has visited the left end and come back with news"""
        r, d, k = s.r, s.d, len(s.r); zig = quiet = short = False
        if d[0] < 3:
            x = ((1, -2, 0) if r[0] == 1 else (0, -1, 0))[d[0]]
            if s.n1 + x < 0:                               # first block empty: the wall folds into the left end
                assert d[0] == 1; zig = short = True; s.n1 = 0
                if s.L == '110': s.L = '10'
                else: s.L = '110'; r[0] -= 1
            else: s.n1 += x
        elif s.L == '110': s.L = ''
        elif s.L == '10':
            if s.n1: s.L = ''; s.n1 -= 1
            else: zig = quiet = True; r[0] -= 1            # run-out of the second kind
        else:
            zig = True
            if s.n1: s.L = '10'; s.n1 -= 1
            else: s.L = '110'; r[0] -= 1
        turn = d[0] == 3; d[0] = 0 if turn or short else d[0] + 1
        for i in range(1, k):
            d[i] = 0
            if i < k - 1: s.R[i] -= 6
            else: s.c += 6
        if k == 1: s.c += 6 * turn; assert not short and r[0]
        else: s.R[0] -= 6 if turn else 3 if short else 0
        if r[0] == 0: s.n1 = s.R.pop(0); r.pop(0); d.pop(0)
        s.merges()
        if any(0 < x < 6 for x in s.R): raise RunOut(s.vis + 1)
        if quiet: s.phi ^= 1
        elif zig and s.phi == 0: s.c += 1; s.phi = 1
        elif zig: s.R.append(s.c); r.append(1); d.append(1); s.c = -1; s.phi = 0
        s.vis += zig
        return zig

    def visit(s):
        while True:
            s.jump()
            if s.move(): return


def wall(r): return '1010' * r


def tokens(m):
    """the tape for the exact macro (run.py); all digits must be 0"""
    assert not any(m.d)
    t = [m.L]
    for n, r in zip(m.lengths(), m.r): t += [n, wall(r)]
    return t + [m.c, '110']


def from_macro(t):
    """the macro's tape after a visit -> the list model's state at that visit"""
    s = ''.join(x if isinstance(x, str) else '<%d>' % x for x in t)
    s = re.sub(r'^((?:110|10|))((?:100)+)(?=1010|<)', lambda g: g[1] + '<%d>' % (len(g[2]) // 3), s)
    L = '110' if s.startswith('110') else '' if s.startswith('<') or s.startswith('1010') and not s.startswith('101010') else '10'
    i = len(L); r, b, cur = [], [], 0; new = True
    while i < len(s):
        if s[i] == '<': j = s.index('>', i); cur += int(s[i + 1:j]); i = j + 1
        elif s.startswith('1010', i):
            if r and not cur: r[-1] += 1
            else: b.append(cur); r.append(1); cur = 0
            i += 4
        elif s.startswith('100', i): cur += 1; i += 3
        else: break
    tail = s[i:]
    if tail == '1110':                                     # arrived in B: one more wall is on its way
        assert cur == 0
        c = b.pop() + 2 if len(b) == len(r) else None; r.pop()
        return L, b[0], r, [0] * len(r), b[1:], c, 1
    assert tail == '10', tail                              # arrived in E: a new wall
    b.append(cur - 1); r.append(1)
    return L, b[0], r, [0] * (len(r) - 1) + [1], b[1:], -1, 0


def macro(t, visits, seconds=100):
    """run.py from tape t: ('ok' or 'HALT' or 'time', the tapes after the visits)"""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from run import run, START, fold
    out = []

    class Stop(Exception): pass

    def log(st, s, tape, trips):
        out.append(list(tape))
        if len(out) >= visits: raise Stop
    step, s, tape = START if t is None else (0, 3, fold(t)); t0 = time.time()
    try:
        while time.time() - t0 < seconds:
            z = run(s, tape, step, 10 ** 10 ** 6, maxtime=seconds, log=log)
            if z[0] == 'HALT': return 'HALT', out
            s, tape, step = z[:3]
    except Stop: return 'ok', out
    return 'time', out


if __name__ == '__main__':
    n, far = int(sys.argv[1]), int(sys.argv[2]); m = Visits(); ok = bad = 0
    for t in macro(None, n)[1][8:]:
        m.visit()
        try: x = from_macro(t)
        except Exception: x = None
        if x != m.state() and x is not None and m.vis < 45:     # the visit of the second kind changes nothing: the macro does not log it
            keep = Visits(*m.state()); m.visit()
        if x == m.state(): ok += 1
        else: bad += 1
    print(ok, 'visits equal,', bad, 'not compared or different; last', m.vis)
    m = Visits(); t0 = time.time()
    while m.vis < far: m.visit()
    print('visit', m.vis, 'walls', len(m.r), 'first block', m.n1, 'irregular blocks (place, R mod 6)', [(i, x % 6) for i, x in enumerate(m.R) if x % 6], '%.0f s' % (time.time() - t0))
