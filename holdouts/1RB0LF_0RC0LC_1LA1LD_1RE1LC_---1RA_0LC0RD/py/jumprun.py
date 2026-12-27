"""Run the wall model from event to event: far jumps over sweeps of the proved map, direct runs for the rest.

In the sweeps of lean/Pass.lean a visit to wall k changes the run on each side of it by a constant that depends only on
the wall's digit, and wall k+1 is visited when the digit was 0, 3 or 5.  So the state after P sweeps is a sum over
visits, found in O(walls) operations (`after`).  A jump ends before the next visit to a wall that is compound or has
fewer than MARGIN blocks on its left, or to the left end.  That sweep (a merge, a birth) is run cell by cell
(c/localrun.c) with every long run shortened to a common length, and the removed blocks are put back afterwards.
The shortening is not proved.  It is tested against direct runs (check) and by using other lengths (the hashes printed
by run must not depend on MARGIN and CUT).

usage: python3 py/jumprun.py check DUMP FIRST      DUMP from c/dump.c (every visit); compare at every stop
       python3 py/jumprun.py run DUMP FIRST LOGVISITS SECONDS [MARGIN CUT]     go on from line FIRST of DUMP
"""

import ctypes, hashlib, math, os, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from model import from_string, State, WALLS, WIDX, TAIL, NEED, DLEFT, DOUT, KIND

_so = os.path.join(tempfile.mkdtemp(), "localrun.so")
subprocess.check_call(["gcc", "-O2", "-shared", "-fPIC", "-o", _so, os.path.join(HERE, "..", "c", "localrun.c")])
lib = ctypes.CDLL(_so)
lib.localrun.restype = ctypes.c_long
lib.localrun.argtypes = [
    ctypes.c_char_p,
    ctypes.c_long,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_char_p,
    ctypes.c_long,
    ctypes.c_longlong,
    ctypes.POINTER(ctypes.c_longlong),
]
T = [1 if k == "T" else 0 for k in KIND]
DL = [-NEED[s] if T[s] else DLEFT[s] for s in range(10)]


def pre(f):
    P = [[0] * 11 for _ in range(10)]
    for s in range(10):
        for r in range(10):
            P[s][r + 1] = P[s][r] + f[(s + r) % 10]
    return P


PT, PL, PO = pre(T), pre(DL), pre(DOUT)
CT, CL, CO = sum(T), sum(DL), sum(DOUT)


def cnt(P, C, s, v):
    q, r = divmod(v, 10)
    return C * q + P[s][r]


# smallest v such that the v-th visit is a T and T-count = m
def inv(s, m):
    q, r = divmod(m - 1, CT)
    v = 10 * q
    for i in range(10):
        if T[(s + i) % 10]:
            if r == 0:
                return v + i + 1
            r -= 1


MARGIN, CUT = 24, 14


class Halt(Exception):
    pass


class Acc:
    def __init__(s, st, passes=0):
        s.lam = st.lam
        s.n = list(st.n)
        s.lit = list(st.lit)
        s.tail = st.tail
        s.p = passes
        s.steps = 0
        s.singles = 0
        s.jumps = 0

    def string(s):
        return State(s.lam, s.n, s.lit, s.tail).string()

    def special(s):
        K = len(s.lit) - 1
        for k in range(1, K + 1):
            if s.lit[k] not in WIDX or s.n[k] < MARGIN:
                return k
        return K + 1

    def after(s, k, P):
        """new n[0..k-1], digits after P passes that all stop below wall k"""
        n = s.n[:k]
        d = []
        v = P
        ap = 0
        for j in range(1, k):
            sj = s.dg[j]
            n[j - 1] += cnt(PO, CO, sj, v)
            n[j] += cnt(PL, CL, sj, v)
            d.append((sj + v) % 10)
            if j == 1:
                ap = 20 * s.n[0] * v  # n[0] never shrinks here: a lower bound for the steps
            v = cnt(PT, CT, sj, v)
        assert v == 0
        return n, d, ap

    def jump(s):
        if s.tail != TAIL:
            return False
        k = s.special()
        if k == 1:
            return False
        s.dg = [None] + [WIDX[x] for x in s.lit[1:k]]
        m = 1
        for j in range(k - 1, 0, -1):
            m = inv(s.dg[j], m)
        P = m - 1
        if P <= 0:
            return False
        n, d, ap = s.after(k, P)
        if any(x < MARGIN for x in n[1:]):
            lo, hi = 0, P
            while hi - lo > 1:
                mid = (lo + hi) // 2
                n, d, ap = s.after(k, mid)
                if any(x < MARGIN for x in n[1:]):
                    hi = mid
                else:
                    lo = mid
            P = lo
            if P == 0:
                return False
            n, d, ap = s.after(k, P)
        s.n[:k] = n
        for j in range(1, k):
            s.lit[j] = WALLS[d[j - 1]]
        s.p += P
        s.steps += ap
        s.jumps += 1
        return True

    def local(s, npass, depth):
        """npass passes by a direct run on shortened runs; walls 1..depth and the run left of them"""
        K = len(s.lit) - 1
        full = depth >= K
        if full:
            depth = K
        g = s.n[: depth + 1]
        srt = sorted(g)
        tau = 36
        for x in srt:
            if x <= tau - 12:
                continue
            if x < tau + 12:
                tau = x + 13
        big = [k for k in range(depth + 1) if g[k] > tau]
        red = {k: max(0, g[k] - (tau + CUT)) for k in big}
        g2 = [g[k] - red.get(k, 0) for k in range(depth + 1)]
        lit = [None] + s.lit[1 : depth + 1]
        if full:
            tp = State(s.lam, g2, lit, s.tail).string()
        else:
            tp = State("", g2, lit, s.tail).string()
        cap = len(tp) + 6000
        out = ctypes.create_string_buffer(cap)
        stp = ctypes.c_longlong()
        r = lib.localrun(tp.encode(), len(tp), 1 if full else 0, npass, out, cap, 10**11, ctypes.byref(stp))
        if r == -1:
            raise Halt(s.p)
        if r == -2:
            return False
        assert r > 0, r
        o = from_string(out.raw[:r].decode())
        bo = [k for k in range(len(o.n)) if o.n[k] > tau]
        i = 0
        for a in bo:  # a wall can vanish: then one new run holds several old ones
            v = o.n[a]
            q = 0
            while i < len(big) and (q == 0 or v - q > tau - 12):
                q += g2[big[i]]
                o.n[a] += red[big[i]]
                i += 1
            assert abs(v - q) <= 14, (tau, g, o)
        assert i == len(big), (tau, g, o)
        if full:
            s.lam, s.n, s.lit, s.tail = o.lam, o.n, o.lit, o.tail
        else:
            assert o.lam == "", o
            s.n = o.n + s.n[depth + 1 :]
            s.lit = [None] + o.lit[1:] + s.lit[depth + 1 :]
            s.tail = o.tail
        s.p += npass
        s.steps += stp.value
        s.singles += 1
        return True

    def single(s):
        K = len(s.lit) - 1
        d = min(4, K)
        while True:
            while d < K and s.n[d] < 16:
                d += 1  # the run at the cut must be long
            if s.local(1, d):
                break
            d = min(K, 2 * d)

    def step(s):
        if not s.jump():
            s.single()


def lines(f, last=None):
    return [l.split()[2] for i, l in enumerate(open(f)) if last is None or i <= last]


def check(dump, first):
    L = lines(dump)
    a = Acc(from_string(L[first]), first)
    c = 0
    while True:
        a.step()
        if a.p >= len(L):
            break
        assert a.string() == L[a.p], ("MISMATCH at visit", a.p)
        c += 1
        last = a.p
    print(f"agree at {c} stops up to visit {last} ({a.jumps} jumps, {a.singles} sweeps cell by cell)")


def run(dump, first, logv, sec):
    lg = lambda x: math.log10(x) if x > 0 else -1
    a = Acc(from_string(lines(dump, first)[first]), first)
    t0 = time.time()
    was = None
    births = 0
    four = []
    near = False
    ratio = []
    hashes = []
    end = "stopped"
    try:
        while time.time() - t0 < sec and a.p < 10**logv:
            a.step()
            inn = a.n[1:-1]  # runs between two walls
            if a.lam == "111111" and was != "111111":
                births += 1
                if len(inn) > 2:
                    four.append((min(map(sum, zip(inn, inn[1:], inn[2:]))), births))
                if births % 100 == 0:
                    hashes.append(hashlib.md5(repr((a.p, a.lam, a.n, a.lit)).encode()).hexdigest()[:8])
            was = a.lam
            small = [i for i, x in enumerate(inn) if x < 24]  # two walls about to merge: how far is the next one?
            if small and not near and len(inn) > 2:
                i = small[0]
                ratio.append(
                    min(inn[q] for q in (i - 1, i + 1) if 0 <= q < len(inn)) / max(inn[max(0, i - 2) : i + 3])
                )
            near = bool(small)
    except Halt:
        end = "HALT"
    print(
        f"{end}: {births} births, 10^{lg(a.p):.2f} visits, at least 10^{lg(a.steps):.2f} steps, {len(a.lit) - 1} walls"
    )
    print("hash at every 100th birth:", *hashes)
    print(
        "closest four walls at a birth (blocks, birth):",
        *sorted(four)[:3],
        "after birth 100:",
        min([f for f in four if f[1] > 100], default=None),
    )
    print("leftmost runs:", *[x if x < 10**9 else f"10^{lg(x):.1f}" for x in a.n[::-1][:8]])
    print(
        f"{len(ratio)} merges; nearest other wall / longest run nearby below",
        {q: sum(r < q for r in ratio) for q in (0.1, 0.01, 0.001)},
    )


if __name__ == "__main__":
    if sys.argv[1] == "check":
        check(sys.argv[2], int(sys.argv[3]))
    else:
        if len(sys.argv) > 6:
            MARGIN, CUT = int(sys.argv[6]), int(sys.argv[7])
        run(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]))
