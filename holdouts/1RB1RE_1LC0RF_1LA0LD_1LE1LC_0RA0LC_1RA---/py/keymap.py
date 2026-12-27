"""Exact run of 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA--- as a map on timers (digits d_i, timers N_i, lead n0, end word).

Between events every sweep adds 1 to V = sum d_i 4^i, n0 += 1, and digit i loses one from its timer at each wrap 3 -> 0.
Events (closed forms; `Stuck` where a case is not covered or the isolation condition fails):
  overflow  V = 4^K - 1 and the carry runs into the end word (rules E of model.py);
  top       the top digit's block runs out: it merges into the end word;
  T_q       digit p (d_p = 2, N_p = 2, all lower digits 3) runs out; q = d_(p+1) picks one of four fusions.
"""
import sys
sys.set_int_max_str_digits(0)
C = [0, 1, 1, 2]
SEP = ['0', '011', '00', '0101']


class Stuck(Exception):
    pass


class KM:
    def __init__(s, n0, d, N, end, sweeps=0):
        s.n0, s.d, s.N, s.end, s.sw = n0, list(d), list(N), end, sweeps
        s.V = sum(x << (2 * i) for i, x in enumerate(s.d))
        s.ev = None

    def state(s):
        return (s.n0, s.d, s.N, s.end)

    def runout_v(s, i):
        """first V' >= V at which a sweep makes block i run out (the sweep that starts at V' - 1 ... ) -- here: the
        value V' - 1 = V at the start of that sweep; None if never before the overflow"""
        K = len(s.d)
        Ni = s.N[i]
        sh = 2 * (i + 1)
        q = 1 << (2 * i)
        hi = s.V >> sh
        # block i = N_i(t) - C[d_i(t)]: runs out when d_i becomes 3 with N_i = 2, or d_i becomes 1 with N_i = 1
        if Ni >= 2:
            v = ((hi + (Ni - 2)) << sh) | (3 * q)       # V after the sweep: d_i = 3 and lower digits 0
        else:
            v = (hi << sh) | q                           # d_i = 1, lower digits 0
        return v - 1

    def bulk(s, t):
        V2 = s.V + t
        for i in range(len(s.d)):
            w = (V2 >> (2 * (i + 1))) - (s.V >> (2 * (i + 1)))
            s.N[i] -= w
            s.d[i] = (V2 >> (2 * i)) & 3
        s.V = V2
        s.n0 += t
        s.sw += t

    def setd(s, d, N):
        s.d, s.N = d, N
        s.V = sum(x << (2 * i) for i, x in enumerate(d))

    def step(s):
        s.step0()
        K = len(s.d)
        if K == 0:
            raise Stuck('no digits')
        if s.end not in ('01', '010101', '01101', '011', ''):
            raise Stuck('end word ' + s.end)
        for i in range(K):
            if s.N[i] - C[s.d[i]] < 1 or (s.N[i] < 2 and not (i == K - 1 and s.d[i] == 0)):
                raise Stuck('short timer left by ' + str(s.ev))

    def step0(s):
        K = len(s.d)
        top = (1 << (2 * K)) - 1
        cand = [(top, 'over', None)]
        for i in range(K):
            v = s.runout_v(i)
            if v < top or (v == top and i == K - 1):
                cand.append((v, 'run', i))
        v, kind, i = min(cand)
        if v < s.V:
            raise Stuck('event in the past')
        if v > s.V:
            s.bulk(v - s.V)
        if kind == 'over' and all(x == 3 for x in s.d) and K and min(n - C[x] for n, x in zip(s.N, s.d)) >= 1:
            # a run-out exactly at the overflow sweep is impossible here (all digits 3 with blocks >= 1)
            return s.overflow()
        if kind == 'run':
            return s.runout(i)
        raise Stuck('overflow with a short block')

    def overflow(s):
        K = len(s.d)
        e = s.end
        nd = [0] * K
        nN = list(s.N)                      # timers unchanged: the 3 -> 0 wrap costs one, the block gains one
        nN = [x - 1 for x in nN]            # wraps
        if e == '01':
            # (1010, n0) then rule L: new lowest digit 1 with timer n0, lead 2
            s.setd([1] + nd, [s.n0] + nN)
            s.n0 = 2; s.sw += 2; s.ev = 'O01'
        elif e == '010101':
            s.setd([1] + nd + [0], [s.n0] + nN + [1])
            s.end = '01'; s.n0 = 2; s.sw += 2; s.ev = 'O010101'
        elif e == '01101':
            s.setd(nd + [0], nN + [1])
            s.end = ''; s.n0 += 1; s.sw += 1; s.ev = 'O01101'
        elif e == '011':
            s.setd(nd, nN)
            s.end = ''; s.n0 += 1; s.sw += 1; s.ev = 'O011'
        elif e == '':
            s.setd(nd, nN)
            s.end = '01'; s.n0 += 1; s.sw += 1; s.ev = 'O-'
        else:
            raise Stuck('end ' + e)

    def runout(s, p):
        d, N, K = s.d, s.N, len(s.d)
        if any(x != 3 for x in d[:p]):
            raise Stuck('low digits')
        if p == K - 1:
            # the top digit merges into the end word, in one sweep
            nd = d[p] + 1
            if not ((nd == 3 and N[p] == 2) or (nd == 1 and N[p] == 1)):
                raise Stuck('top')
            s.setd([0] * p, [x - 1 for x in N[:p]])
            s.end = SEP[nd] + s.end
            s.n0 += 1; s.sw += 1; s.ev = 'top'
            return
        if not (d[p] == 2 and N[p] == 2):
            raise Stuck('internal run-out of type (%d,%d)' % (d[p], N[p]))
        w = [5 * 4 ** (p - 1 - i) + 1 for i in range(p)]
        low = [N[i] - w[i] for i in range(p)]
        if any(x < 2 for x in low):
            raise Stuck('a lower digit runs out inside the fusion')
        q = d[p + 1]
        if q == 2:
            ds = 5 * 4 ** p + 1
            s.setd([0] * (p + 1) + d[p + 2:], low + [N[p + 1] - 1] + N[p + 2:])
            s.n0 += ds
        elif q == 1:
            ds = 5 * 4 ** p + 2
            s.setd([1] + [0] * p + [1] + d[p + 2:], [s.n0 + ds - 2] + low + [N[p + 1] - 1] + N[p + 2:])
            s.n0 = 2
        elif q == 0:
            ds = 5 * 4 ** p + 1
            if p == 0:                      # the lead takes the block of digit 1
                s.setd(d[2:], N[2:])
                s.n0 += ds + N[1]
                s.sw += ds
                s.ev = 'T0'
                return
            s.setd([0] * p + d[p + 2:], low[:p - 1] + [low[p - 1] + N[p + 1]] + N[p + 2:])
            s.n0 += ds
        else:
            ds = 5 * 4 ** p + 2
            up, Nu = list(d[p + 2:]), list(N[p + 2:])
            c, i = 2, 0
            while c and i < len(up):
                x = up[i] + c
                if x >= 4:
                    up[i], Nu[i], c = x - 4, Nu[i] - 1, 1
                else:
                    up[i], c = x, 0
                i += 1
            if c:
                # the +2 carry runs into the end: an overflow inside the fusion (first near 10^5142 steps)
                if s.end != '01':
                    raise Stuck('T3 carry off the top, end ' + s.end)
                k = len(up)
                P = 4 ** p
                b = s.n0 - 3 * P
                if b < 2:
                    raise Stuck('T3 off the top: short new digit')
                if k == 0:
                    s.setd([0] * (p + 2), [b] + low + [N[p + 1]])
                    s.n0 = 16 * P + 1
                    s.sw += 17 * P + 1
                else:
                    Nu = [x - 1 for x in N[p + 2:]]
                    if p == 0:
                        s.setd([1, 0, 1] + [0] * (k - 1), [16 * P, b + N[p + 1] - 1] + Nu)
                    else:
                        s.setd([1, 0] + [0] * p + [1] + [0] * (k - 1),
                               [16 * P, b] + low[:p - 1] + [low[p - 1] + N[p + 1] - 1] + Nu)
                    s.n0 = 2
                    s.sw += 17 * P + 2
                s.ev = 'T3top'
                return
            if p == 0:                      # the new lowest digit takes the block of digit 1
                s.setd([1] + up, [s.n0 + ds - 2 + N[1] - 1] + Nu)
            else:
                s.setd([1] + [0] * p + up, [s.n0 + ds - 2] + low[:p - 1] + [low[p - 1] + N[p + 1] - 1] + Nu)
            s.n0 = 2
        s.sw += ds
        s.ev = 'T%d' % q


def check(e):
    """Compare the map with accel2.py event by event up to 10^e steps."""
    import collections
    import accel2
    R, CC = accel2.R, accel2.C

    def regular(ch):
        if ch[0][0] != '':
            return False
        for sep, n in ch[1:-1]:
            if sep not in R or n is None or n < 1:
                return False
        return (ch[-1][1] is None and ch[-1][0] in ('01', '011', '01101', '010101')) or \
            (ch[-1][1] is not None and ch[-1][0] in R)

    def snap(r):
        ch = r.chunks
        body = ch[1:-1] if ch[-1][1] is None else ch[1:]
        end = ch[-1][0] if ch[-1][1] is None else ''
        return (ch[0][1], [R[s] for s, n in body], [n + CC[R[s]] for s, n in body], end)

    r = accel2.Run()
    while not (regular(r.chunks) and r.chunks[-1] == ('01', None)):
        if not r.bulk():
            r.overflow() if r.overflow_shape() else r.sweep()
    n0, d, N, end = snap(r)
    km = KM(n0, d, N, end, r.sweeps)
    lim = 10 ** e
    cnt = collections.Counter()
    checked = 0
    while r.steps < lim:
        km.step()
        cnt[km.ev] += 1
        while r.sweeps < km.sw:
            if not r.bulk():
                r.overflow() if r.overflow_shape() else r.sweep()
        if r.sweeps != km.sw or not regular(r.chunks) or snap(r) != km.state():
            print('MISMATCH after', km.ev, 'at sweep', km.sw)
            return False
        checked += 1
    print('checked', checked, 'events against accel2.py, up to 10^%d steps:' % (len(str(r.steps)) - 1), dict(cnt))
    return True


def run(k):
    """k events from the first sweep start with lead 2 (the Lean state sInit: digit 1 with timer 5, end 01)."""
    import collections
    s = KM(2, [1], [5], '01')
    cnt = collections.Counter()
    P = 1000000007
    for _ in range(k):
        s.step()
        cnt[s.ev] += 1
    h = (len(s.d), s.n0 % P, sum(x * (i + 1) for i, x in enumerate(s.N)) % P,
         sum(x * (i + 1) for i, x in enumerate(s.d)) % P, ['01', '010101', '01101', '011', ''].index(s.end))
    print(k, 'events, sweeps ~10^%d' % len(str(s.sw)), dict(cnt))
    print('fingerprint (digits, lead, sum (i+1) N_i, sum (i+1) d_i mod 10^9+7, end):', *h)


if __name__ == '__main__':
    if sys.argv[1:2] == ['check']:
        sys.exit(0 if check(int(sys.argv[2])) else 1)
    elif sys.argv[1:2] == ['run']:
        run(int(sys.argv[2]))
    else:
        print('usage: keymap.py check E | run K')
