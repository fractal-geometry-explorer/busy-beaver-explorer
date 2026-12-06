import sys, time
from sideacc import *

def wcount(calls, cyc, side):
    """prefix counts of calls to `side` in the W call stream"""
    c = [0]
    for sd, q in calls: c.append(c[-1] + (sd == side))
    return c

class Hub:
    def __init__(self, tape, lo_c, hi_c, retL, retR, tmax, ncap=10**6):
        W = [tape.get(p) for p in range(lo_c, hi_c+1)]; p = tape.pos - lo_c; s = tape.st; w = len(W)
        self.lo_c = lo_c; self.calls = []; self.cum_st = [0]; self.cfg = [(tuple(W), p, s)]; seen = {}; steps = 0
        self.cyc = None; self.e1 = [0]; e1 = 0; self.halt = False
        while len(self.calls) < tmax and len(self.calls) < 60000:
            key = (tuple(W), p, s)
            if key in seen:
                s0 = seen[key]; self.cyc = (s0, len(self.calls) - s0); break
            seen[key] = len(self.calls)
            # run until a call
            k = 0
            while 0 <= p < w:
                r = W[p]; tr = T[(s, r)]
                if tr is None: self.halt = True; break
                if (s, r) in WATCH: e1 += 1
                W[p] = tr[0]; p += tr[1]; s = tr[2]; steps += 1; k += 1
                if k > ncap: self.halt = True; break
            if self.halt: break
            if p < 0:
                sd = -1; rt = retL.get(s, 'unk')
                if rt == 'unk': rt = retL[s] = self.learnL(s)
                p = 0
            else:
                sd = +1; rt = retR.get(s, 'unk')
                if rt == 'unk': rt = retR[s] = self.learnR(s)
                p = w - 1
            if rt is None: self.halt = True; break
            self.calls.append((sd, s)); s = rt
            self.cum_st.append(steps); self.cfg.append((tuple(W), p, s)); self.e1.append(e1)
        self.n_done = len(self.calls)
    def stream(self, side):
        if self.cyc:
            s0, L = self.cyc
            return [q for sd, q in self.calls[:s0] if sd == side], [q for sd, q in self.calls[s0:s0+L] if sd == side]
        return [q for sd, q in self.calls if sd == side], []
    def _f(self, arr, n):
        if n <= self.n_done: return arr[n]
        s0, L = self.cyc; qq, rm = divmod(n - s0, L)
        return arr[s0 + rm] + qq * (arr[s0+L] - arr[s0])
    def count(self, side, n):
        if not hasattr(self, '_c'): self._c = {}
        if side not in self._c: self._c[side] = wcount(self.calls, self.cyc, side)
        return self._f(self._c[side], n)
    def index_of(self, side, k):
        """W index (number of calls made, 1-based position) of the k-th call to side"""
        c = self.count(side, self.n_done) if True else 0
        arr = self._c[side]
        def search(lo, hi, base, target):
            while lo < hi:
                mid = (lo + hi) // 2
                if arr[mid] - base >= target: hi = mid
                else: lo = mid + 1
            return lo
        if k <= arr[self.n_done]: return search(0, self.n_done, 0, k)
        if not self.cyc: return None
        s0, L = self.cyc; per = arr[s0+L] - arr[s0]
        if per == 0: return None
        qq = (k - arr[s0] - 1) // per; rem = k - arr[s0] - qq * per
        return search(s0, s0 + L, arr[s0], rem) + qq * L
    def at(self, n):
        if n <= self.n_done: return self.cfg[n], self.cum_st[n], self.e1[n]
        s0, L = self.cyc; qq, rm = divmod(n - s0, L)
        return self.cfg[s0+rm], self._f(self.cum_st, n), self._f(self.e1, n)

BS = None
import sideacc as _sa
def try_jump(tape, h, a, b, wL, wR, tcap):
    _sa._memo.clear(); _sa.BUDGET[0] = 0
    lo_c, hi_c = h - a, h + b
    if not lo_c <= tape.pos <= hi_c:
        return None     # the head must start inside the hub (the run before a jump may not have come back to it)
    if wL == 'c': wL = make_cuts(BS, -1, lo_c - 1, 10, 30)
    if wR == 'c': wR = make_cuts(BS, +1, hi_c + 1, 10, 30)
    Lcells = [tape.get(p) for p in range(lo_c - 1, tape.lo() - 1, -1)]
    Rcells = [tape.get(p) for p in range(hi_c + 1, tape.hi() + 1)]
    retL, retR = {}, {}
    hub = Hub.__new__(Hub)
    hub.learnL = lambda q: real_excursion(-1, Lcells, 0, q)
    hub.learnR = lambda q: real_excursion(+1, Rcells, 0, q)
    hub.__init__(tape, lo_c, hi_c, retL, retR, tcap)
    Tmax = tcap if hub.cyc else hub.n_done
    if hub.halt: Tmax = min(Tmax, hub.n_done)
    uL, vL = reduce_stream(*hub.stream(-1)); uR, vR = reduce_stream(*hub.stream(+1))
    chL = SideChain(-1, Lcells, wL, uL, vL, retL, hub.count(-1, Tmax))
    chR = SideChain(+1, Rcells, wR, uR, vR, retR, hub.count(+1, Tmax))
    Tsafe = Tmax
    for side, ch in ((-1, chL), (+1, chR)):
        if ch.first_bad is not None:
            ix = hub.index_of(side, ch.first_bad)
            if ix is not None: Tsafe = min(Tsafe, ix - 1)
    if Tsafe <= 0: return None
    (W, p, s), stW, e1W = hub.at(Tsafe)
    Lc, stL, e1L = chL.materialize(hub.count(-1, Tsafe))
    Rc, stR, e1R = chR.materialize(hub.count(+1, Tsafe))
    return dict(T=Tsafe, steps=stW + stL + stR, e1=e1W + e1L + e1R, W=W, p=p, s=s, Lc=Lc, Rc=Rc, lo_c=lo_c, hi_c=hi_c)

def apply(tape, j):
    # strip trailing zeros
    Lc = list(j['Lc']); Rc = list(j['Rc'])
    while Lc and Lc[-1] == 0: Lc.pop()
    while Rc and Rc[-1] == 0: Rc.pop()
    new = Tape()
    lo_c = j['lo_c']
    cells = {}
    for i, v in enumerate(Lc): cells[lo_c - 1 - i] = v
    for i, v in enumerate(j['W']): cells[lo_c + i] = v
    for i, v in enumerate(Rc): cells[j['hi_c'] + 1 + i] = v
    tape.L = []; tape.R = []
    for p, v in cells.items():
        if v: tape.set(p, v)
    tape.pos = lo_c + j['p']; tape.st = j['s']; tape.t += j['steps']; tape.e1 += j['e1']

def diag(tape, h, a, b, wL, wR, tcap):
    lo_c, hi_c = h - a, h + b
    Lcells = [tape.get(p) for p in range(lo_c - 1, tape.lo() - 1, -1)]
    Rcells = [tape.get(p) for p in range(hi_c + 1, tape.hi() + 1)]
    retL, retR = {}, {}
    hub = Hub.__new__(Hub)
    hub.learnL = lambda q: real_excursion(-1, Lcells, 0, q)
    hub.learnR = lambda q: real_excursion(+1, Rcells, 0, q)
    hub.__init__(tape, lo_c, hi_c, retL, retR, tcap)
    print('hub cyc', hub.cyc, 'halt', hub.halt, 'calls', hub.calls[:12], 'retL', retL, 'retR', retR)
    Tmax = tcap if hub.cyc else hub.n_done
    for side, cells, w in ((-1, Lcells, wL), (+1, Rcells, wR)):
        u, v = hub.stream(side)
        ch = SideChain(side, cells, w, u, v, retL if side < 0 else retR, hub.count(side, Tmax))
        print('side', side, 'first_bad', ch.first_bad, 'levels', len(ch.levels))
        for j, Lv in enumerate(ch.levels[:8]):
            print('  lev', j, 'u', Lv.u[:6], len(Lv.u), 'v', Lv.v[:6], len(Lv.v), 'anom', Lv.anom, 'cyc', Lv.cyc, 'done', Lv.n_done)

class BndStats:
    """excursion entry/return states per boundary b (between cells b-1 and b), from a direct run"""
    def __init__(self):
        from collections import defaultdict
        self.R = defaultdict(lambda: defaultdict(set)); self.L = defaultdict(lambda: defaultdict(set))
        self.pR = {}; self.pL = {}; self.prev = None
        self.nR = defaultdict(int); self.nL = defaultdict(int)
    def __call__(self, tp):
        p = tp.pos; pr = self.prev; self.prev = p
        if pr is None: return
        if p == pr + 1:
            if p in self.pL: self.L[p][self.pL.pop(p)].add(tp.st); self.nL[p] += 1
            else: self.pR[p] = tp.st
        elif p == pr - 1:
            b = pr
            if b in self.pR: self.R[b][self.pR.pop(b)].add(tp.st); self.nR[b] += 1
            else: self.pL[b] = tp.st
    def ok(self, side, b, need=3):
        d, n = (self.R, self.nR) if side > 0 else (self.L, self.nL)
        if n[b] < need: return None
        return all(len(v) == 1 for v in d[b].values())

def make_cuts(bs, side, first, minw, maxw, nlev=200):
    """block widths for a side whose first cell is `first`; cut where returns were consistent"""
    # boundary index for a cut after k cells of the side
    def bnd(k): return first + k if side > 0 else first - k + 1
    known = []
    k = 1
    while k < 4000:
        o = bs.ok(side, bnd(k))
        if o is None and k > 60 and all(bs.ok(side, bnd(k + i)) is None for i in range(1, 30)): break
        known.append(o); k += 1
    obs = [i for i, o in enumerate(known) if o is not None]
    pat = None; bestlen = 0
    for p in range(1, 8):
        f = {}; length = 0
        for i in reversed(obs):
            r = i % p
            if r in f and f[r] != known[i]: break
            f[r] = known[i]; length = obs[-1] - i
        if length > bestlen + 2: pat = (p, dict(f)); bestlen = length
    def good(k):
        i = k - 1
        if i < len(known) and known[i] is not None: return known[i]
        if pat:
            p, f = pat
            return f.get(i % p, True)
        return True
    widths = []; pos = 0
    for _ in range(nlev):
        w = minw
        while w < maxw and not good(pos + w): w += 1
        widths.append(w); pos += w
    return widths
