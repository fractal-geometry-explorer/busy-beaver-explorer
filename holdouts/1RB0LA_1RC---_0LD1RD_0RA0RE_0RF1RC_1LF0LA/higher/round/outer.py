#!/usr/bin/env python3
"""The outer region as a driven system: only the walkers that pass all full levels, staircases as one object.

Usage: python3 outer.py [last level] [visits=all] [show]
Behind k full levels (Fill.v, Emerge.v) one visit stands for 2^(k+1) restarts, so the run comes to the
2.8-millionth restart in 3 minutes.  Prints for each level when it is full, the walkers' digits, the tape behind it, and its first visits in
units of 4^(N+1).  Every side condition of the round model is checked (class Fail).
tape tokens: int g = gap g then a mark; ('S', i) = the gaps 2*4^k - 2, k = i+1 .. 2, then the staircase end E."""
import sys
sys.set_int_max_str_digits(0)
p4 = lambda k: 1 << (2 * k)
Z2 = lambda n: 12 + (2 * p4(n + 1) - 32) // 3
INF = float('inf'); LOG = [0, 9e9, 9e9, 0, 0]      # marks, bits of the least J // n and K // n, small overflows, odd marks
BEST = {}
def near(n, d):
    """d = blanks beyond the one distance that halts (../../busycoq/round/Halt.v); keeps the least |d|/4^n by level"""
    s = abs(d); e = s.bit_length() - 2 * n; q = (s << 40 >> 2 * n) if e < 8 else 1 << 60
    if q < BEST.get(n, 1 << 61): BEST[n] = q
class Fail(Exception): pass
def req(c, m):
    if not c: raise Fail(m)
def walk(T, w, n, z, t):
    """a walker with trail T, lack w, n digits in a gap with z blanks left, tape t behind the gap's mark (a list, next token
    LAST).  Returns its blocks, digits at death, blanks left over, tape left; margins in LOG."""
    ks = []
    while True:
        if z == INF: return ks + [T + 2 * w - 4 * n + 1], n, INF, t
        LOG[0] += 1; h = z >> 1
        if h <= w:
            T += 2 * h; w -= h; z -= 2 * h; req(w <= p4(n + 1) - 2, 'low'); req(t, 'end of tape')
            x = t.pop()
            if z == 0:
                if type(x) is not tuple: T += 6; w = 4 * w + 5; n += 1; z = x; continue
                i = x[1]; T += 6; w = 4 * w + 5
                if i == 0:                              # E itself (mark of the present gap is its first run)
                    req(t and type(t[-1]) is not tuple and t[-1] >= 11, 'E gap')
                    w = 256 * ((w - 5) // 4) + 229; T += 35; n += 4; z = t.pop(); z = z if z == INF else z - 11; continue
                n += 1; q = p4(i + 1)
                if 16 * q <= 15 * w:                    # the whole staircase without an overflow (stair_run)
                    i0 = i - 1; req(w <= p4(n + 1) - 2, 'low'); req(type(t[-1]) is not tuple and t[-1] >= 11, 'E gap')
                    a, b = divmod(256 * ((15 * w - 16 * q + 45 << 2 * i0) + 211) - 54165, 15); assert b == 0
                    c, b = divmod(2 * 4 * q + 12 * i0 + 85, 3); assert b == 0
                    w = a; T += c; n += i0 + 4; z = t.pop(); z = z if z == INF else z - 11; continue
                t.append(('S', i - 1)); z = 2 * q - 2; continue
            if type(x) is tuple:
                req(x[1] > 0, 'odd at staircase end'); t.append(('S', x[1] - 1)); x = 2 * p4(x[1] + 1) - 2
            v = (2 * p4(n + 1) - 5) // 3 - w
            K = 4 * w + 13 if x == INF else min((x - 4) >> 1, 4 * w + 13); req(K >= 2 * n + 5, 'odd K'); LOG[4] += 1; LOG[2] = min(LOG[2], (K // n).bit_length())
            if v % 4 == 0: req(3 * (v // 4) + p4(n) != 1 and 6 * (v // 4) != p4(n) + 2, 'odd v0')
            if v % 4 == 3: req(6 * (v // 4) != p4(n) - 4, 'odd v3')
            T += 11 + 2 * K; w = 4 * w + 13 - K; n += 1; z = x if x == INF else x - 4 - 2 * K; continue
        near(n, z - (2 * w + Z2(n) + 4))
        if z >= 2 * w + Z2(n) + 9:
            return ks + [T + 2 * w - 4 * n + 1], n, z - 2 * w - Z2(n) - 9, t
        J = min(h - w, p4(n)); req(J >= 5, 'over J'); LOG[1] = min(LOG[1], (J // n).bit_length()); LOG[3] += J < 2 * n + 5
        ks.append(T + 2 * w - 4 * n + 1)
        if J >= 2 * n + 5:
            z -= 2 * (w + J); T = 4 * n - 7 + 2 * J; w = p4(n) - J; n -= 1; continue
        req(z % 2 == 0, 'small overflow'); x = t.pop()
        if type(x) is tuple: req(x[1] > 0, 'small overflow at staircase end'); t.append(('S', x[1] - 1)); x = 2 * p4(x[1] + 1) - 2
        K = 2 * n - 2; req(x >= 2 * K, 'small overflow gap')
        T = 4 * n - 1 + 2 * J + 2 * K; w = p4(n + 1) + 5 - 4 * J - K; z = x - 2 * K
def walker(T, w, n, tape):
    """tape: list, next token first is tape[-1] (a gap)"""
    t = tape; z = t.pop(); z = z if z == INF else z - 11; ks, m, left, t = walk(T, w, n, z, t); req(left > 0, 'left 0')
    t += [left, ('S', m - 1)] + ks[::-1]; return m, t
class Level:
    def __init__(s, N, T0, w0):
        s.N, s.T0, s.w0 = N, T0, w0; P = p4(N + 1); y = 4 * (N + 10); h = 0
        while 6 * y * 16 <= 5 * P - 11 * N - 25: y *= 16; h += 1
        s.h = h; r = (y + N) // 5
        a, b = divmod(8 * P + 30 * N + 82 - 36 * r, 3); assert b == 0; s.Tf = a
        a, b = divmod(256 * ((15 * (24 * r - 4 * N - 3) - 16 * p4(N) + 45 << 2 * (N - 2)) + 211) - 54165, 15); assert b == 0; s.wf = a
    def begins(s): return 2 * s.w0 + Z2(s.N) + 20
    def takes(s, m): return 2 * p4(s.N + 1) - 2 * (24 * ((((s.N + 10) << 4 * m) - s.N) // 5) + 4 * s.N + 3) + Z2(s.N) + 9
    def out(s, m):
        """trail, lack, digits of the walker that passes the level when it is odd with m marks (m <= h)"""
        N = s.N
        if m: r = (((4 * (N + 10)) << 4 * (m - 1)) + N) // 5; J = p4(N) - 1 - (24 * r - 4 * N - 3)
        else: J = p4(N) - 2 * N - 10
        w = 4 * (p4(N + 1) - J) + 5; T = 4 * N + 3 + 2 * J; i = N - 3
        a, b = divmod(256 * ((15 * w - 16 * p4(N - 1) + 45 << 2 * i) + 211) - 54165, 15); assert b == 0
        c, b = divmod(2 * p4(N) + 12 * i + 85, 3); assert b == 0
        return T + c, a, 2 * N + 2
def num(x):
    if x == INF: return 'endless'
    b = x.bit_length()
    if x < 10**6: return str(x)
    for e in (b - 1, b):
        d = x - (1 << e); a = abs(d); l = a.bit_length()
        if a < 1 << (e - 2): return '2^%d%s%s' % (e, '+' if d >= 0 else '-', a if a < 10**9 else '%.4f*2^%d' % ((a >> max(0, l - 50)) / 2.0 ** (min(l, 50) - 1), l - 1))
    return '%.4f*2^%d' % ((x >> max(0, b - 50)) / 2.0 ** (min(b, 50) - 1), b - 1)
def words(t): return ' '.join(num(x) if type(x) is not tuple else 'S%d' % (x[1] + 1) for x in reversed(t))
def rel(t, N, k=14):
    """first tokens; a gap as a multiple of 4^(N+1), so 2 is the gap of a full level"""
    out = []
    for x in t[:-k:-1]:
        if type(x) is tuple: out.append('S%+d' % (x[1] + 1 - N) if x[1] < 9 * N else 'S%.3fN' % ((x[1] + 1) / N)); continue
        if x == INF: out.append('endless'); continue
        e = x.bit_length() - 1; m = (x >> max(0, e - 60)) / 2.0 ** min(e, 60); e -= 2 * N + 2
        out.append('%.5f' % (m * 2.0 ** e) if abs(e) < 12 else '%.4f*2^%d' % (m, e) if abs(e) < 6 * N else '%.4f*2^(%.3f*2N)' % (m, (e + 2 * N) / 2 / N))
    return ' '.join(out)
def state(L, tape):
    """(odd, m) if the tape begins with the lead gap of level L followed by exactly m marks of the law, else None"""
    x = tape[-1]; od = L.T0 + 2 * L.w0 - 4 * L.N + 1; ev = L.T0 + 2 * L.w0 - L.N + 25; e = L.N
    if x not in (od, ev): return None
    y = 9 * (e + 10) * (-4 if x == od else 16); b = 2 * p4(e + 1); m = 0
    while tape[-2 - m] == b + (6 * e - 10 + y) // 5: y *= 16; m += 1
    if x == od and tape[-2 - m] != ('S', e - 1): return ('odd?', m)
    return ('odd' if x == od else 'even', m)
def run(top, tape, L, show=None, cap=10**9, rest=0):
    """one walker after another enters the tape behind the full levels; reports when level L is full"""
    F = 0; vis = 0; digs = []; mk = []; first = None; t0 = time.time()
    while F <= top and vis < cap:
        d, tape = walker(L.T0, L.w0, L.N, tape); vis += 1; rest += 2 << F if F == 0 or vis > 1 else 1 << F; digs.append(d); st = state(L, tape); mk.append(st)
        tape[-1] -= L.T0 - 3 * L.N - 14; req(tape[-1] >= 11, 'lead')        # the lower levels turn odd again
        if first is None and st: first = vis
        if show: show(vis, d, st, tape)
        if F and vis <= 7: print('   visit', vis, 'digits', d, st, '|', rel(tape, L.N), flush=True)
        if st == ('odd', L.h + 1):
            kinds = [a for i, a in enumerate(mk) if i == 0 or (a is None) != (mk[i - 1] is None) or (a and a[0] == 'odd?')]
            print('level %d (%d digits, h %d) full after %d visits, restart %d; lead gap from visit %s; forms %s; walkers that passed %s | behind it: %s | marks, least J, least K, small overflows, odd marks %s | %.1f s' % (F, L.N, L.h, vis, rest, first,
                kinds[:12], [x for x in digs if x != L.N][-16:], words(tape[:-L.h - 3][-24:])[:900], LOG, time.time() - t0), flush=True)
            del tape[-L.h - 3:]; print('   behind it, relative to the next level:', rel(tape, 2 * L.N + 3)); F += 1; L = Level(2 * L.N + 3, L.Tf, L.wf); vis = 0; digs = []; mk = []; first = None
    return L, tape
def pure():
    """the pure run of the round model (from the empty tape): its first restart with the front part even, and the tape behind"""
    import model
    r = []; c = 0
    while True:
        r = [[a, int(b)] for a, b in model.cycle(r)[0]]; c += 1
        if r[:4] == [[0, 1296], [1, 6], [0, 8628], [1, 6]] and len(r) > 4: break
    t = []; i = 4
    while i < len(r):
        if r[i:i + 4] == [[0, 6], [1, 12], [0, 2], [1, 4]]:
            k = 0
            while t and t[-1] == 2 * p4(k + 2) - 2: t.pop(); k += 1
            t.append(('S', k)); i += 4
        else: t.append(r[i][1]); i += 2
    t.append(INF); t[0] -= 8631; return c, t[::-1]
if __name__ == '__main__':
    import time
    top = int(sys.argv[1]); cap = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
    c, t = pure(); print('pure run: restart', c, 'has', words(t), 'behind the front part')
    run(top, t, Level(13, 8684, 57667301), (lambda v, d, st, t: print(v, d, st, '|', words(t)[:700])) if len(sys.argv) > 3 else None, cap, c)
    q = sorted((v, n) for n, v in BEST.items()); print('distance to a halt, least |d|/4^n (level):', ', '.join('%.5f (%d)' % (v / 2**40, n) for v, n in q[:8]))
