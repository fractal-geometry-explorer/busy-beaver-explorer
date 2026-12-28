"""The timer map of keymap.py with lazy timers (as accel3.py), for long runs, and the measurements of where it could get stuck.

Digits are indexed from the top (j = 0 the highest); K digits, V the counter value, E the number of overflows at the
end word 01.  Digit j (bottom index i = K-1-j) has the timer N = A_j - 4^j E - floor(V / 4^(i+1)) with a constant A_j,
and its block runs out at the clock X = E + V/4^K equal to key_j = (4 (A_j - 2) + 3) / 4^(j+1) (N >= 2).  A bulk is
V += t; an overflow at 01 is E += 1, V = 1 and a new lowest digit.  Every other event materializes the lowest few
digits, runs keymap.KM on them and writes them back.
"""
import sys, heapq, os
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import keymap
from keymap import KM, Stuck

ENDS = ['01', '010101', '01101', '011', '']


class LM:
    def __init__(s, n0, d, N, end, sw=0):
        # d, N bottom-first
        s.E = 0
        s.K = len(d)
        s.V = sum(x << (2 * i) for i, x in enumerate(d))
        s.n0, s.end, s.sw = n0, end, sw
        s.A = [0] * s.K          # top-first
        s.heap = []
        s.nev = 0
        s.ev = None
        s.hook = None
        for i in range(s.K):
            s.setN(i, N[i])

    # ---- digits
    def jof(s, i):
        return s.K - 1 - i

    def getN(s, i):
        j = s.K - 1 - i
        return s.A[j] - (s.E << (2 * j)) - (s.V >> (2 * (i + 1)))

    def getd(s, i):
        return (s.V >> (2 * i)) & 3

    def setN(s, i, N):
        j = s.K - 1 - i
        A = N + (s.E << (2 * j)) + (s.V >> (2 * (i + 1)))
        s.A[j] = A
        if N >= 2:
            num = 4 * (A - 2) + 3
        else:
            num = 4 * (A - 1) + 1
        heapq.heappush(s.heap, (num >> (2 * (j + 1)), j, N >= 2, A))
        if len(s.heap) > 4 * s.K + 1000:
            s.rebuild()

    def rebuild(s):
        h = []
        for j, A in enumerate(s.A):
            i = s.K - 1 - j
            N = A - (s.E << (2 * j)) - (s.V >> (2 * (i + 1)))
            num = 4 * (A - 2) + 3 if N >= 2 else 4 * (A - 1) + 1
            h.append((num >> (2 * (j + 1)), j, N >= 2, A))
        heapq.heapify(h)
        s.heap = h

    # ---- next event
    def next_event(s):
        """(V at the event sweep start, kind, bottom index)"""
        K = s.K
        top = (1 << (2 * K)) - 1
        best = None
        h = s.heap
        while h:
            ip, j, big, A = h[0]
            if j >= K or s.A[j] != A:
                heapq.heappop(h)
                continue
            break
        # integer-part ordering is coarse: collect all live entries with minimal integer part, compare exactly
        if not h:
            return top, 'over', None
        ip0 = h[0][0]
        cands = []
        tmp = []
        while h and h[0][0] <= ip0 + 1:
            e = heapq.heappop(h)
            tmp.append(e)
            ip, j, big, A = e
            if j < K and s.A[j] == A:
                cands.append(e)
        for e in tmp:
            if e[1] < K and s.A[e[1]] == e[3]:
                heapq.heappush(h, e)
        res = (top, 'over', None)
        for ip, j, big, A in cands:
            num = 4 * (A - 2) + 3 if big else 4 * (A - 1) + 1
            vd = (num << (2 * (K - j - 1))) - (s.E << (2 * K)) - 1
            i = K - 1 - j
            if vd < top or (vd == top and i == K - 1):
                if (vd, 'run', i) < res:
                    res = (vd, 'run', i)
        return res

    def bulk(s, t):
        s.V += t
        s.n0 += t
        s.sw += t

    # ---- materialized events
    def mat(s, m):
        d = [s.getd(i) for i in range(m)]
        N = [s.getN(i) for i in range(m)]
        return d, N

    def writeback(s, m, km):
        """replace the lowest m digits by km's digits"""
        newd, newN = km.d, km.N
        m2 = len(newd)
        K2 = s.K - m + m2
        V2 = ((s.V >> (2 * m)) << (2 * m2)) + sum(x << (2 * i) for i, x in enumerate(newd))
        up = s.A[:s.K - m]
        s.K, s.V = K2, V2
        s.A = up + [0] * m2
        for i in range(m2):
            s.setN(i, newN[i])
        s.n0, s.end = km.n0, km.end
        s.sw = km.sw
        s.ev = km.ev

    def step(s):
        v, kind, i = s.next_event()
        if v < s.V:
            raise Stuck('event in the past')
        if v > s.V:
            s.bulk(v - s.V)
        K = s.K
        if kind == 'over':
            if s.end == '01':
                # all digits 3 with blocks >= 1 is checked by keymap; check the lowest digit's timer only cheaply
                s.E += 1
                s.V = 1
                s.K = K + 1
                s.A.append(0)
                s.setN(0, s.n0)
                s.n0 = 2
                s.sw += 2
                s.ev = 'O01'
                s.nev += 1
                return
            m = K
        else:
            p = i
            if p >= K - 1:
                m = K
            else:
                m = min(K, p + 2)
                if s.getd(p + 1) == 3:
                    # T3: +2 at p+2 with carry
                    if m < K:
                        x = s.getd(m)
                        m += 1
                        if x >= 2:
                            while m < K and s.getd(m) == 3:
                                m += 1
                            m = min(K, m + 1)
        d, N = s.mat(m)
        km = KM(s.n0, d, N, s.end, s.sw)
        if m < K:
            km.runout_partial = True
        if s.hook:
            s.hook(s, kind, i, d, N)
        if kind == 'over':
            if not (all(x == 3 for x in d) and min(n - keymap.C[x] for n, x in zip(N, d)) >= 1):
                raise Stuck('overflow with a short block')
            km.overflow()
        else:
            if m < K and i == m - 1:
                raise Stuck('internal')
            KMrunout(km, i, m < K)
        # checks on the new low digits
        for ii in range(len(km.d)):
            topd = (m == K and ii == len(km.d) - 1)
            if km.N[ii] - keymap.C[km.d[ii]] < 1 or (km.N[ii] < 2 and not (topd and km.d[ii] == 0)):
                raise Stuck('short timer left by ' + str(km.ev))
        s.writeback(m, km)
        s.nev += 1


def KMrunout(km, p, partial):
    if partial:
        # the real top is above: keymap.runout must not treat km's top as the tape top, and a carry may not leave km
        K = len(km.d)
        if p == K - 1:
            raise Stuck('partial top')
        if km.d[p + 1] == 3:
            up = km.d[p + 2:]
            c, i = 2, 0
            while c and i < len(up):
                x = up[i] + c
                c = 1 if x >= 4 else 0
                i += 1
            if c:
                raise Stuck('partial carry')
    km.runout(p)


def fingerprint(s):
    P = 1000000007
    K = s.K
    d = [s.getd(i) for i in range(K)]
    N = [s.getN(i) for i in range(K)]
    return (K, s.n0 % P, sum(x * (i + 1) for i, x in enumerate(N)) % P, sum(x * (i + 1) for i, x in enumerate(d)) % P,
            ENDS.index(s.end))



import math
import bisect
import collections


def lg4(x):
    return math.log2(x) / 2 if x > 0 else -99.0


def margins(k, every=100000):
    """Run k events; at each fusion of digit p > 0 record the log4 margin min_i log4((N_i - 3) / (5 4^(p-1-i))) of the
    digits below it (the map needs it >= 0).  Prints the tightest fusions."""
    rec = []

    def hook(s, kind, i, d, N):
        if kind == 'run' and 0 < i < len(d) - 1 and d[i] == 2:
            best = min((lg4(max(N[ii] - 3, 1)) - lg4(5) - (i - 1 - ii), ii) for ii in range(i))
            rec.append((s.nev, len(str(s.sw)), s.K, i, d[i + 1], best[0], best[1]))
    s = LM(2, [1], [5], '01')
    s.hook = hook
    cnt = collections.Counter()
    try:
        while s.nev < k:
            s.step()
            cnt[s.ev] += 1
            if s.nev % every == 0:
                print(s.nev, 'events, sweeps ~10^%d' % (len(str(s.sw)) - 1), 'K', s.K, flush=True)
    except Stuck as e:
        print('STUCK at event', s.nev, e)
    print(dict(cnt))
    rec.sort(key=lambda r: r[5])
    print('tightest fusions (event, sweeps ~10^x, K, p, q, log4 margin, tight digit i):')
    for r in rec[:12]:
        print('  %d 10^%d %d %d %d %.2f %d' % (r[0], r[1] - 1, r[2], r[3], r[4], r[5], r[6]))
    return rec


def gaps(s, top=8):
    """For each digit u, g_u = (run-out moment of the first lower digit to run out after u - that of u) / period of u.
    A fusion of u needs g_u >= about 5.  Returns the smallest (g, bottom index)."""
    K = s.K
    S = []
    for j in range(K):
        i = K - 1 - j
        N = s.getN(i)
        A = s.A[j]
        num = 4 * (A - 2) + 3 if N >= 2 else 4 * (A - 1) + 1
        S.append(num << (2 * (K - j - 1)))
    lower, res = [], []
    for j in range(K - 1, -1, -1):
        k = bisect.bisect_left(lower, S[j])
        if k < len(lower):
            i = K - 1 - j
            diff = lower[k] - S[j]
            res.append((diff / (1 << (2 * (i + 1))) if diff.bit_length() - 2 * (i + 1) < 1000 else float('inf'), i))
        bisect.insort(lower, S[j])
    res.sort()
    return res[:top]


def topclocks(s, n=6):
    """The run-out moments of the n highest digits, in overflows (they never change while the digit lives)."""
    out = []
    for j in range(n):
        i = s.K - 1 - j
        A = s.A[j]
        num = 4 * (A - 2) + 3 if s.getN(i) >= 2 else 4 * (A - 1) + 1
        out.append((s.getd(i), s.getN(i), num / 4 ** (j + 1)))
    return out


if __name__ == '__main__':
    import time
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'check':
        # the same fingerprint as keymap.py run K
        k = int(sys.argv[2])
        s = LM(2, [1], [5], '01')
        while s.nev < k:
            s.step()
        print(k, 'events, sweeps ~10^%d' % (len(str(s.sw)) - 1))
        print('fingerprint', *fingerprint(s))
    elif cmd == 'margins':
        margins(int(sys.argv[2]))
    elif cmd == 'gaps':
        s = LM(2, [1], [5], '01')
        for k in map(int, sys.argv[2:]):
            while s.nev < k:
                s.step()
            print('event', k, 'K', s.K, 'smallest g:', ' '.join('%.3g@%d' % gi for gi in gaps(s)))
    elif cmd == 'top':
        s = LM(2, [1], [5], '01')
        for k in map(int, sys.argv[2:]):
            while s.nev < k:
                s.step()
            print('event', k, 'K', s.K, 'overflows so far', s.E)
            for j, (d, N, X) in enumerate(topclocks(s)):
                print('  digit %d from the top: d=%d N=%.4g runs out at overflow %.6g' % (j, d, N, X))
    else:
        print('usage: timer_far.py check K | margins K | gaps K1 K2 ... | top K1 K2 ...')
