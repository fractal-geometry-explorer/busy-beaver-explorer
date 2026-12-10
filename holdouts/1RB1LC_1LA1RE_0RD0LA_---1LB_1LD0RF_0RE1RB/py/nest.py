"""Nested-counter accelerated simulator for 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB (py/accel.py, generalized).

py/accel.py accelerates the run around one *base*: at a tick start the head, in A, reads 0 at the base cell and moves
right onto a 1, and from one tick start to the next only two binary counters change, L (digit pairs `00`/`11` left of
the base) and R (single cells right of it), each by +1, at a cost of G(k) + F(j) steps (k, j the carry lengths).
From 1.275·10^127 steps (epoch 34) this stops working because the bases nest:

* level 2: 2^13 ticks at base 163, then 2^10 ticks at base 349, then 163 again, ... (a cycle, ~1.25·10^6 steps);
* level 3: about 2^33 of those cycles, then a phase of the pair (817, 1011) (2^15 and 2^8 ticks a cycle) for about
  2^22 of its cycles (~1.2·10^13 steps), then (163, 349) again, ... (~1.08·10^16 steps a level-3 cycle);
* and presumably deeper.

Seen from one return to the first base of a pair to the next, the cells inside come back unchanged and again only two
counters move. So this simulator works with *anchors*: a leaf anchor is a base cell (it occurs at every tick start
there); a pair anchor (X, Y) occurs when X occurs after Y has occurred since its last occurrence. Every anchor N has
the same model as py/accel.py's base: between consecutive occurrences only L_N (pairs left of it) and R_N (single
cells right of it) change, by +1, and a tick of N costs C_N + G_N(k) + F_N(j) steps, where G_N counts the steps taken
from cells left of L_N's first pair (+ LMARGIN), F_N those from R_N's first cell on, C_N the rest (0 for a leaf).

* `phase(A, stops)` runs A's ticks until an anchor in `stops` occurs: runs of ticks whose carries stay inside the
  known digits are applied arithmetically, the others are run by `advance(A)` and *measured*: the cells they change
  must be the carried digits, their split costs must match the tables (or extend them), and they must not visit the
  left end, blank tape at the right, or any part of a stop anchor (else their carry lengths are never batched).
* `advance(N)` reaches N's next occurrence: in C for a leaf or a short pair tick; for a pair (X, Y) otherwise by
  `phase(X, until Y)` then `phase(Y, until X)`, recursively. While a tick of N is measured, batches inside it must keep
  their carries off N's own counters (a fence), so every step N's tables count is taken in C.
* `drive` finds the structure: a leaf as in py/accel.py (most frequent tick start); a leaf tick of more than EXCURSION
  steps with another frequent tick start p gives the pair (leaf, p); a tick that cannot be finished within LEAF_CAP C
  steps (an unknown phase) is driven by a nested `drive` until the anchor comes back, which gives the pair
  (anchor, what the nested drive found).

From epoch 36 (9.07·10^182 steps) four more rules are needed:

* a long tick of a leaf *inside a pair* that is spent at another frequent base p gives the pair (pair, p) (an
  excursion of a pair); so levels 3, 4, 5, ... form as the run goes;
* step attribution: there the counter of a level is the upper digits of the counter one level down, so the fence
  would stop the level below from batching at all while a tick of the level above is measured. Instead every anchor
  also learns, from its own measured ticks, how many of its steps fall left of / right of the bounds of each enclosing
  measurement (tables GT, FT, by carry length); a batch inside such a measurement may then carry into that region and
  adds those steps to it. The fence is kept for carries whose steps there are not known yet (NEST_ATTRIB=0: fence only);
* a leaf that gets stuck or lost before its first batch is skipped until the next rebuild (the most frequent tick start
  can be a low digit of the real base);
* a nested drive gives up after GIVEUP anchors that made no progress and the caller starts afresh: in epoch 36 the
  bases move by a few cells from one level-5 cycle to the next, and every leaf near a dead anchor touches it.

Everything is exact (the tables are checked on every measured tick); `tape` mode stops at an exact step count so that
the result can be compared with a direct run.

usage:
  python3 nest.py run 'T Z W' STEPS [EVENTS_OUT]   run from one event for STEPS steps; log events and end visits
  python3 nest.py tape 'T Z W' STEPS OUT           run exactly STEPS steps from the event; write `t h q cells lo`
"""
import sys, os, time, ctypes
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np

M = "1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB"
EXCURSION = 20000        # a leaf tick longer than this, with another frequent tick start, makes a pair
LEAF_CAP = 2 * 10 ** 8   # C steps one leaf tick may take before the phase is "lost"
DIRECT_MAX = 2 * 10 ** 7  # a pair tick expected to be shorter than this is run in C in one go
MAX_STUCK = 400          # measured ticks in a row with no batch before a phase gives up
LMARGIN = 2              # see the docstring (with 0 the level-2 C alternates by one step)
FMARGIN = 8              # fence margin
MAXDEPTH = 40
MAXLEVEL = int(os.environ.get('NEST_MAXLEVEL', '99'))   # for cross-checks: no anchors above this level
GIVEUP = 4               # a nested drive returns after this many anchors that made no progress
ATTRIB = os.environ.get('NEST_ATTRIB', '1') == '1'   # 0: the plain fence, as up to 9.07e182 (see batch)
SPLIT_PAIRS = os.environ.get('NEST_SPLIT', '1') == '1'   # 0: pairs made from an excursion of a pair are measured by totals (experimental, see learn_totals)


class Halt(Exception): pass


def sci(t, p=6):
    """t in scientific notation, also past the float range (the run passes 1.8·10^308 steps)."""
    if t < 10 ** 15: return '%.*g' % (p, t)
    d = str(t); return '%s.%se+%d' % (d[0], d[1:p], len(d) - 1)


def tz1(x):
    k = 0
    while x & 1: x >>= 1; k += 1
    return k


def count_ge(a, b, j):
    """#{t in [a, b): t has at least j trailing ones}"""
    if j == 0: return b - a
    p = 1 << j
    return b // p - a // p


def digits(cells):
    r = list(cells) + ([0] if len(cells) % 2 else [])
    return ''.join({(1, 0): '0', (1, 1): '1', (0, 0): '_', (0, 1): 'x'}[(r[i], r[i+1])] for i in range(0, len(r), 2))


_lib = None
def _getlib():
    global _lib
    if _lib is None:
        import hashlib, tempfile
        d = os.path.dirname(os.path.abspath(__file__))
        src = next(p for p in (os.path.join(d, '../c/nest_fast.c'), os.path.join(d, 'nest_fast.c')) if os.path.exists(p))
        h = hashlib.sha256(open(src, 'rb').read()).hexdigest()[:12]
        so = os.path.join(tempfile.gettempdir(), 'nest_fast_%s.so' % h)
        if not os.path.exists(so):
            tmp = so + '.%d.tmp' % os.getpid()
            if os.system('gcc -O2 -shared -fPIC -o %s %s' % (tmp, src)) != 0: raise RuntimeError('cannot build ' + src)
            os.replace(tmp, so)
        _lib = ctypes.CDLL(so)
    return _lib


def leaf(b): return ('L', b)
def pair(x, y): return ('P', x, y)
def name(n): return str(n[1]) if n[0] == 'L' else '(%s,%s)' % (name(n[1]), name(n[2]))
def level(n): return 1 if n[0] == 'L' else 1 + max(level(n[1]), level(n[2]))
def leaves(n): return {x for x in subtree(n) if x[0] == 'L'}
def subtree(n):
    if n[0] == 'L': return {n}
    return {n} | subtree(n[1]) | subtree(n[2])


class Nest:
    def __init__(s, log=print, verbose=False):
        s.log = log; s.verbose = verbose
        s.m = M.encode()
        s.arr = np.zeros(1 << 16, dtype=np.uint8); s.off = -(1 << 15)
        s.h = 0; s.q = 0; s.t = 0; s.lo = 0; s.hi = 0
        s.events = []; s.edges = []; s.evf = None
        s.nodes = []; s.seen = {}; s.cnt = Counter(); s.tabs = {}
        s.meas = []
        s.rec = (ctypes.c_longlong * 4096)()
        s.nrec = 0
        s.stats = Counter()
        s.halted = None
        s.from_exc = set()
        s.noexc = set()        # leaves whose long ticks are not turned into pairs (see drive)
        s.from_pexc = set()    # pairs made from an excursion of a pair: measured by totals (see learn_totals)
        s.noleaf = set()       # leaves that got stuck without a batch: find_leaf skips them (see drive)
        s.nbatch = Counter()   # batches per anchor
        s.hook = None          # called between ticks of a phase (the tape is a whole configuration then)

    # ---- tape -----------------------------------------------------------------------------------------------------
    def get(s, p):
        i = p - s.off
        return int(s.arr[i]) if 0 <= i < len(s.arr) else 0
    def put(s, p, v): s.arr[p - s.off] = v
    def ensure(s, lo, hi):
        """Make the array cover [lo - 2^15, hi + 2^15]."""
        mg = 1 << 15
        if lo - mg >= s.off and hi + mg < s.off + len(s.arr): return
        ones = np.flatnonzero(s.arr) + s.off
        a = min(lo, int(ones.min()) if len(ones) else lo) - 2 * mg
        b = max(hi, int(ones.max()) if len(ones) else hi) + 2 * mg
        new = np.zeros(b - a, dtype=np.uint8)
        new[ones - a] = 1
        s.arr = new; s.off = a
    def ones_range(s):
        o = np.flatnonzero(s.arr)
        return (int(o[0]) + s.off, int(o[-1]) + s.off) if len(o) else (0, 0)
    def load_event(s, t, z, W):
        cells = [0] + [1, 0] * z
        for d in W: cells += [1, 1] if d == '1' else [1, 0]
        s.ensure(0, len(cells))
        for i, v in enumerate(cells): s.put(i, v)
        s.h = 0; s.q = 2; s.t = t; s.lo = 0; s.hi = len(cells)

    def load_cfg(s, t, h, q, cells, lo):
        """Start from any configuration: cells[i] at lo + i, the head at lo + h in state q (a letter)."""
        s.ensure(lo, lo + len(cells))
        for i, c in enumerate(cells): s.put(lo + i, int(c))
        s.h = lo + h; s.q = 'ABCDEF'.index(q); s.t = t; s.lo = lo; s.hi = lo + len(cells)

    def cfg(s):
        lo, hi = s.ones_range()
        lo = min(lo, s.h); hi = max(hi, s.h)
        return (s.t, s.h - lo, 'ABCDEF'[s.q], ''.join(map(str, s.arr[lo - s.off: hi + 1 - s.off].tolist())), lo)

    def record_event(s):
        if s.get(s.h) != 0: s.events.append((s.t, None, None)); return
        p = s.h + 1; z = 0
        while s.get(p) == 1 and s.get(p + 1) == 0: z += 1; p += 2
        hi = s.ones_range()[1]
        W = digits([s.get(j) for j in range(p, hi + 1)])
        prev = next((e for e in reversed(s.events) if e[1] is not None), None)
        if prev is not None and z < prev[1]: s.noexc.clear(); s.noleaf.clear()
        s.events.append((s.t, z, W))
        if s.evf: s.evf.write('%d %d %s\n' % (s.t, z, W)); s.evf.flush()
        if s.verbose: s.log('E %s z=%d len=%d' % (sci(s.t), z, len(W)))

    # ---- anchors --------------------------------------------------------------------------------------------------
    def add(s, n):
        if n in s.seen: return n
        if n[0] == 'P': s.add(n[1]); s.add(n[2])
        s.nodes.append(n); s.seen[n] = 0
        if s.verbose: s.log('anchor %s (level %d) at %s' % (name(n), level(n), sci(s.t)))
        return n

    def tab(s, n):
        if n not in s.tabs: s.tabs[n] = {'Ls': [], 'Rs': [], 'G': {}, 'F': {}, 'C': None, 'Ckey': None, 'snap': None, 'est': None,
                                 'GT': {}, 'FT': {}}
        return s.tabs[n]

    # ---- C stepping -----------------------------------------------------------------------------------------------
    def cstep(s, stops, maxsteps):
        """Step in C until a node of `stops` occurs (returns ('at', set of nodes occurring then)) or maxsteps
        (returns ('cap', most frequent non-leaf tick start or None)); events and right-end arrivals are recorded on
        the way; a halt raises Halt."""
        lib = _getlib()
        nn = len(s.nodes); idx = {n: i for i, n in enumerate(s.nodes)}
        IA = ctypes.c_int * max(nn, 1); LA = ctypes.c_longlong * max(nn, 1)
        ty = IA(*[0 if n[0] == 'L' else 1 for n in s.nodes]); ce = LA(*[0] * nn)
        cx = IA(*[idx[n[1]] if n[0] == 'P' else 0 for n in s.nodes]); cy = IA(*[idx[n[2]] if n[0] == 'P' else 0 for n in s.nodes])
        st = IA(*[1 if n in stops else 0 for n in s.nodes])
        nm = len(s.meas)
        MA = ctypes.c_longlong * max(nm, 1)
        total = 0; nrec0 = s.nrec
        while True:
            s.ensure(min(s.h, s.lo), max(s.h, s.hi))
            off = s.off; n = len(s.arr)
            for i, nd in enumerate(s.nodes): ce[i] = nd[1] - off if nd[0] == 'L' else 0
            se = IA(*[s.seen[nd] for nd in s.nodes]); cn = LA(*[0] * nn); occ = IA(*[0] * nn)
            mpl = MA(*[max(m[0] - off, -(1 << 62)) for m in s.meas]); mpr = MA(*[min(m[1] - off, 1 << 62) for m in s.meas])
            ml = MA(*[0] * nm); mr = MA(*[0] * nm)
            last1 = s.ones_range()[1] - off
            io = (ctypes.c_longlong * 10)(s.h - off, s.q, 0, 0, s.lo - off, s.hi - off, 0, last1, -1, s.nrec)
            lib.nrun(ctypes.c_char_p(s.m), s.arr.ctypes.data_as(ctypes.c_void_p), ctypes.c_longlong(n), io,
                     ctypes.c_longlong(maxsteps - total), nn, ty, ce, cx, cy, se, st, cn, nm, mpl, mpr, ml, mr,
                     s.rec, 1, 1, occ)
            k = io[2]; total += k; s.t += k
            s.h = io[0] + off; s.q = io[1]; s.lo = io[4] + off; s.hi = io[5] + off; s.nrec = io[9]
            for i, nd in enumerate(s.nodes):
                s.seen[nd] = se[i]
                if cn[i]: s.cnt[nd] += cn[i]
            for j, m in enumerate(s.meas): m[2] += ml[j]; m[3] += mr[j]
            reason = io[6]
            if reason == 5: s.halted = s.t + 1; raise Halt(s.t + 1)
            if reason == 1:
                return ('at', {s.nodes[i] for i in range(nn) if occ[i]})
            if reason == 2: s.record_event()
            if reason == 3:
                s.edges.append((s.t, 'ABCDEF'[s.q], ''.join(str(s.get(p)) for p in range(s.h - 24, s.h))))
                if s.verbose: s.log('END %s %s ...%s' % ((sci(s.edges[-1][0]),) + s.edges[-1][1:]))
            if reason == 4:
                recs = [s.rec[i % 4096] + off for i in range(max(nrec0, s.nrec - 4096), s.nrec)]
                return ('cap', Counter(recs).most_common(1)[0][0] if recs else None)

    # ---- one anchor's next occurrence -----------------------------------------------------------------------------
    def advance(s, N, stops, tmax):
        """Reach the next occurrence of N or of a node in stops. Returns ('at', occ) with occ the nodes occurring
        then (containing N or a stop), ('tmax',), or ('lost', p)."""
        T = s.tab(N)
        if N[0] == 'L' or (T['est'] is not None and T['est'] <= DIRECT_MAX):
            cap = LEAF_CAP if N[0] == 'L' else 2 * T['est'] + 10 ** 5
            lim = min(cap, tmax - s.t)
            r = s.cstep(stops | {N}, lim)
            if r[0] == 'at': return r
            if s.t >= tmax: return ('tmax',)
            if N[0] == 'L': return ('lost', r[1])
            s.stats['pair_fallback'] += 1
        X, Y = N[1], N[2]
        if not s.seen[N]:
            r = s.phase(X, stops | {Y}, tmax)
            if r[0] != 'stop': return r
            if r[1] & stops: return ('at', r[1])
        r = s.phase(Y, stops | {X}, tmax)
        if r[0] != 'stop': return r
        return ('at', r[1])

    # ---- a regime of ticks of A -----------------------------------------------------------------------------------
    def phase(s, A, stops, tmax):
        """Reach an occurrence of A, then run A's ticks until a node of stops occurs: ('stop', occ). Other
        returns: ('tmax',), ('lost', p), ('excursion', p) (a leaf tick with another frequent base), ('stuck',)."""
        r = s.advance(A, stops, tmax)
        if r[0] != 'at': return r
        if r[1] & stops: return ('stop', r[1])
        T = s.tab(A)
        stuck = 0
        while True:
            if s.t >= tmax: return ('tmax',)
            if s.hook: s.hook(s)
            if s.batch(A, T, tmax): stuck = 0
            if s.t >= tmax: return ('tmax',)
            r = s.measured_tick(A, T, stops, tmax)
            if r[0] == 'stop' or r[0] in ('tmax', 'lost'): return r
            if r[0] == 'excursion': return r
            stuck += 1
            if stuck > MAX_STUCK:
                if s.verbose: s.log('phase %s stuck at %s' % (name(A), sci(s.t)))
                return ('stuck',)

    def fence(s):
        if not s.meas: return -(1 << 62), (1 << 62)
        return max(m[0] for m in s.meas) + FMARGIN, min(m[1] for m in s.meas) - FMARGIN

    def batch(s, A, T, tmax):
        C = T['C']
        if C is None or T['snap'] is None: return False
        for P in s.nodes:
            if P[0] == 'P' and P[1] == A and s.seen[P]: return False
        Ls, Rs, G, F = T['Ls'], T['Rs'], T['G'], T['F']
        nl, nr = len(Ls), len(Rs)
        if not nl or not nr: return False
        if not s.frame_ok(A, T): return False
        # each enclosing measurement mo counts the steps left of mo[0] and right of mo[1]: a carry is allowed when
        # it stays off mo's region (the fence: it adds no such steps) or when the steps it adds there are known
        # from this anchor's measured ticks (GT, FT), which are then added to mo
        pl, pr = s.bounds(A, T)
        kcap, jcap = nl, nr
        att = []
        for mo in s.meas:
            nle = 0
            while nle < nl and Ls[nle] >= mo[0] + FMARGIN: nle += 1
            nre = 0
            while nre < nr and Rs[nre] <= mo[1] - FMARGIN: nre += 1
            fk = nl if nle == nl else max(nle - 1, 0)
            fj = nr if nre == nr else max(nre - 1, 0)
            gt = T['GT'].get(mo[0], {}) if mo[0] <= pl and ATTRIB else {}
            ft = T['FT'].get(mo[1], {}) if mo[1] >= pr and ATTRIB else {}
            ka = 0
            while ka < nl and (ka < fk or ka in gt): ka += 1
            ja = 0
            while ja < nr and (ja < fj or ja in ft): ja += 1
            kcap = min(kcap, ka); jcap = min(jcap, ja)
            att.append((mo, gt, ft))
        if any(s.get(p) != s.get(p + 1) for p in Ls[:kcap + 1]):   # a pair that is no digit: measure first
            s.stats['pair_reset'] += 1; return False
        L = sum(s.get(p) << i for i, p in enumerate(Ls)); R = sum(s.get(p) << i for i, p in enumerate(Rs))
        ks = next((x for x in range(kcap) if x not in G), kcap)
        js = next((x for x in range(jcap) if x not in F), jcap)
        dl = ((1 << ks) - 1 - L) % (1 << ks) if ks < nl else (1 << nl) - 1 - L
        dr = ((1 << js) - 1 - R) % (1 << js) if js < nr else (1 << nr) - 1 - R
        d = min(dl, dr)
        if d <= 0: return False
        def cost_of(d):
            c = C * d
            for k in range(nl):
                nk = count_ge(L, L + d, k) - count_ge(L, L + d, k + 1)
                if nk: c += G[k] * nk
            for j in range(nr):
                nj = count_ge(R, R + d, j) - count_ge(R, R + d, j + 1)
                if nj: c += F[j] * nj
            return c
        cost = cost_of(d)
        if s.t + cost > tmax:
            lo_, hi_ = 0, d
            while lo_ < hi_:
                mid = (lo_ + hi_ + 1) // 2
                if s.t + cost_of(mid) <= tmax: lo_ = mid
                else: hi_ = mid - 1
            d = lo_
            if d == 0: return False
            cost = cost_of(d)
        for mo, gt, ft in att:
            for k in range(nl):
                if gt.get(k):
                    nk = count_ge(L, L + d, k) - count_ge(L, L + d, k + 1)
                    if nk: mo[2] += gt[k] * nk
            for j in range(nr):
                if ft.get(j):
                    nj = count_ge(R, R + d, j) - count_ge(R, R + d, j + 1)
                    if nj: mo[3] += ft[j] * nj
        L2, R2 = L + d, R + d
        # write only the digits that change: a carry never reaches past the known carry lengths, so digits
        # further out (possibly stale) are left exactly as they are
        cl, cr = L ^ L2, R ^ R2
        for i, p in enumerate(Ls):
            if (cl >> i) & 1: v = (L2 >> i) & 1; s.put(p, v); s.put(p + 1, v)
        for i, p in enumerate(Rs):
            if (cr >> i) & 1: s.put(p, (R2 >> i) & 1)
        s.t += cost
        for n, v in T['snap'].items(): s.seen[n] = v
        for P in s.nodes:
            if P[0] == 'P' and P[2] == A: s.seen[P] = 1
        s.nbatch[A] += 1; s.stats['batches'] += 1; s.stats['batches_l%d' % level(A)] += 1
        return True

    def frame(s, T):
        """The cells from L's last pair to R's last digit, digits blanked."""
        a, b = T['Ls'][-1], T['Rs'][-1] + 1
        x = s.arr[a - s.off: b - s.off].copy()
        for p in T['Ls']: x[p - a] = 0; x[p + 1 - a] = 0
        for p in T['Rs']: x[p - a] = 0
        return (a, b, x)

    def set_frame(s, A, T):
        T['frame'] = s.frame(T)

    def frame_ok(s, A, T):
        """Between occurrences of A only its digits change, so the rest of the frame must be as at the last
        measured tick. If not (the tape changed under a cached table), the tables are dropped."""
        f = T.get('frame')
        if f is None or f[0] != T['Ls'][-1] or f[1] != T['Rs'][-1] + 1: return False   # measure first
        if np.array_equal(f[2], s.frame(T)[2]): return True
        s.stats['frame_reset'] += 1
        T['C'] = None; T['G'].clear(); T['F'].clear(); T['GT'].clear(); T['FT'].clear(); T['frame'] = None
        return False

    def bounds(s, A, T):
        if A[0] == 'L': return A[1], A[1] - 1
        if T['Ls'] and T['Rs']: return T['Ls'][0] + 2 + LMARGIN, T['Rs'][0] - 1
        return -(1 << 61), (1 << 61)

    def measured_tick(s, A, T, stops, tmax):
        """One tick of A (we are at an occurrence of A), run by advance and checked against / learned into A's
        tables. Returns what advance returned, as ('stop', occ) for a stop, or ('ok',)."""
        Ls, Rs = T['Ls'], T['Rs']
        nl, nr = len(Ls), len(Rs)
        L = sum(s.get(p) << i for i, p in enumerate(Ls)); R = sum(s.get(p) << i for i, p in enumerate(Rs))
        k = tz1(L) if L != (1 << nl) - 1 else None
        j = tz1(R) if R != (1 << nr) - 1 else None
        b = A[1] if A[0] == 'L' else None
        pl, pr = s.bounds(A, T)
        lo_ref, hi_ref = s.ones_range()
        span = (min(lo_ref, s.lo) - 2, max(hi_ref, s.hi) + 3)
        before = s.arr[span[0] - s.off: span[1] - s.off].copy()
        t0 = s.t; ne0 = len(s.events); nd0 = len(s.edges); lo0 = s.lo
        stopleaves = set()
        for S in stops: stopleaves |= {x for x in subtree(S) if x[0] == 'L'}
        sl0 = {x: s.cnt[x] for x in stopleaves}
        outer = [(mo, mo[2], mo[3]) for mo in s.meas]
        m = [pl, pr, 0, 0]
        split = A not in s.from_pexc or SPLIT_PAIRS
        if split: s.meas.append(m)
        nrec0 = s.nrec
        try:
            r = s.advance(A, stops, tmax)
        finally:
            if split: s.meas.pop()
        s.stats['measured'] += 1
        if r[0] != 'at': return r
        if r[1] & stops: return ('stop', r[1])
        cost = s.t - t0
        T['est'] = cost
        T['snap'] = {n: s.seen[n] for n in subtree(A)}
        touched = s.lo < lo0 or len(s.events) > ne0 or len(s.edges) > nd0 or any(s.cnt[x] != sl0[x] for x in stopleaves)
        # excursion of a leaf: a long tick with another frequent base
        if A[0] == 'L' and cost > EXCURSION and s.nrec > nrec0 and A not in s.noexc and s.nbatch[A]:
            recs = [s.rec[i % 4096] + s.off for i in range(max(nrec0, s.nrec - 4096), s.nrec)]
            p, c = Counter(recs).most_common(1)[0]
            if c >= 64 and leaf(p) not in stopleaves: return ('excursion', p)
        # cells changed
        lo_ref2, hi_ref2 = s.ones_range()
        span2 = (min(span[0], lo_ref2 - 2, s.lo - 2), max(span[1], hi_ref2 + 3, s.hi + 3))
        s.ensure(span2[0], span2[1])
        after = s.arr[span2[0] - s.off: span2[1] - s.off]
        bfull = np.zeros(span2[1] - span2[0], dtype=np.uint8); bfull[span[0] - span2[0]: span[1] - span2[0]] = before
        ch = (np.flatnonzero(bfull != after) + span2[0]).tolist()
        base = b if b is not None else s.base_of(A)
        lch = [p for p in ch if p < base]; rch = [p for p in ch if p > base]
        if base in ch: rch = rch  # the base cell itself (a leaf's) is not a digit; ignore as py/accel.py does
        G, F = T['G'], T['F']
        # right side (single cells)
        okr = True; exp = set()
        if j is not None:
            exp = {Rs[i] for i in range(j + 1)}
            okr = set(rch) == exp
        else:
            new = [p for p in rch if p not in set(Rs)]
            if set(Rs) <= set(rch) and new and all(p > (Rs[-1] if Rs else base) for p in new) \
                    and all(s.get(p) == 0 for p in new[:-1]) and s.get(new[-1]) == 1:
                Rs += new; j = len(Rs) - 1
            else:
                okr = False; exp = set(Rs)   # a carry through all known digits that does not extend them
        if not okr:
            bad = [p for p in rch if p not in exp]
            lowest = min(bad) if bad else base
            Rs[:] = [p for p in Rs if p < lowest]
            for x in [x for x in F if x >= len(Rs)]: del F[x]
            for tb in T['FT'].values():
                for x in [x for x in tb if x >= len(Rs)]: del tb[x]
            j = None
        # left side (pairs)
        okl = True; expl = set()
        if k is not None:
            for i in range(k + 1): expl |= {Ls[i], Ls[i] + 1}
            okl = set(lch) == expl
        else:
            known = set()
            for p in Ls: known |= {p, p + 1}
            new = [p for p in lch if p not in known]
            newp = sorted({p if (p - base) % 2 == 0 else p - 1 for p in new}, reverse=True)
            if known <= set(lch) and newp and all(p < (Ls[-1] if Ls else base) for p in newp) \
                    and all(s.get(p) == s.get(p + 1) for p in newp) and set(new) == {x for p in newp for x in (p, p + 1)} \
                    and all(s.get(p) == 0 for p in newp[:-1]) and s.get(newp[-1]) == 1:
                Ls += newp; k = len(Ls) - 1
            else:
                okl = False; expl = known
        if not okl:
            bad = [p for p in lch if p not in expl]
            highest = max(bad) if bad else base
            Ls[:] = [p for p in Ls if p > highest + 1]
            for x in [x for x in G if x >= len(Ls)]: del G[x]
            for tb in T['GT'].values():
                for x in [x for x in tb if x >= len(Ls)]: del tb[x]
            k = None
        # costs
        if touched:
            if k is not None: G.pop(k, None)
            if j is not None: F.pop(j, None)
            return ('ok',)
        if k is None or j is None or not Ls or not Rs or (pl, pr) != s.bounds(A, T):
            return ('ok',)
        if not split:
            return s.learn_totals(A, T, k, j, cost)
        if T['Ckey'] != (Ls[0], Rs[0]): T['C'] = None; T['Ckey'] = (Ls[0], Rs[0])
        s.set_frame(A, T)
        mid = cost - m[2] - m[3]
        if T['C'] is None: T['C'] = mid
        elif T['C'] != mid:
            s.stats['mismatch'] += 1; s.log('C mismatch %s %s %d %d' % (name(A), sci(s.t), T['C'], mid))
            T['C'] = None; G.clear(); F.clear(); T['GT'].clear(); T['FT'].clear(); return ('ok',)
        else: s.stats['checks'] += 1
        for tb, x, v, nm in ((G, k, m[2], 'G'), (F, j, m[3], 'F')):
            if x in tb:
                s.stats['checks'] += 1
                if tb[x] != v:
                    s.stats['mismatch'] += 1; s.log('%s mismatch %s %s k=%d %d %d' % (nm, name(A), sci(s.t), x, tb[x], v))
                    del tb[x]
            else:
                tb[x] = v
        # the steps of this tick left of / right of each enclosing measurement's bounds (see batch)
        for mo, l0, r0 in outer:
            for tabs, x, v, ok, nm in ((T['GT'], k, mo[2] - l0, mo[0] <= pl, 'GT'), (T['FT'], j, mo[3] - r0, mo[1] >= pr, 'FT')):
                if not ok: continue
                tb = tabs.setdefault(mo[0] if nm == 'GT' else mo[1], {})
                if x in tb:
                    s.stats['checks'] += 1
                    if tb[x] != v:
                        s.stats['mismatch'] += 1; s.log('%s mismatch %s %s x=%d %d %d' % (nm, name(A), sci(s.t), x, tb[x], v))
                        del tb[x]
                else:
                    tb[x] = v
        return ('ok',)

    def learn_totals(s, A, T, k, j, cost):
        """A pair's tick without the position split: no fence, so ticks of the anchors inside it batch while it is
        measured, and only the total cost is known. The tables are learned from totals: cost = C + G[k] + F[j] fixes
        G[k] when F[j] is known and F[j] when G[k] is known (C, G and F are defined up to a shift between them, fixed
        by setting G = F = 0 for the first tick); a tick whose k and j are both new is only used to start the tables."""
        G, F = T['G'], T['F']
        Ls, Rs = T['Ls'], T['Rs']
        if T['Ckey'] != (Ls[0], Rs[0]):
            T['C'] = None; T['Ckey'] = (Ls[0], Rs[0]); G.clear(); F.clear()
        s.set_frame(A, T)
        if T['C'] is None or (not G and not F):
            T['C'] = cost; G.clear(); F.clear(); G[k] = 0; F[j] = 0
            return ('ok',)
        C = T['C']
        if k in G and j in F:
            s.stats['checks'] += 1
            if C + G[k] + F[j] != cost:
                s.stats['mismatch'] += 1; s.log('total mismatch %s %s k=%d j=%d %d %d' % (name(A), sci(s.t), k, j, C + G[k] + F[j], cost))
                T['C'] = None; G.clear(); F.clear()
        elif k in G: F[j] = cost - C - G[k]
        elif j in F: G[k] = cost - C - F[j]
        return ('ok',)

    def base_of(s, A):
        """The cell separating L and R of a pair anchor: its first leaf."""
        while A[0] == 'P': A = A[1]
        return A[1]

    # ---- finding the structure ------------------------------------------------------------------------------------
    def find_leaf(s, stops, tmax):
        lim = min(10 ** 5, tmax - s.t)
        c0 = {n: s.cnt[n] for n in s.nodes if n[0] == 'L'}
        nrec0 = s.nrec
        r = s.cstep(stops, lim)
        if r[0] == 'at': return r
        if s.t >= tmax: return ('tmax',)
        cnt = Counter({n[1]: s.cnt[n] - c0.get(n, 0) for n in s.nodes if n[0] == 'L'})
        cnt.update(s.rec[i % 4096] + s.off for i in range(max(nrec0, s.nrec - 4096), s.nrec))
        for S in stops:
            for x in leaves(S): cnt.pop(x[1], None)
        for x in s.noleaf: cnt.pop(x[1], None)
        cnt = +cnt
        if not cnt: return ('none',)
        return ('leaf', cnt.most_common(1)[0][0])

    def drive(s, stops, tmax, depth=0):
        """Run, finding anchors, until a node of stops occurs: returns ('stop', occ, node) with node the anchor this
        drive had reached, ('tmax',), or (a nested drive only) ('giveup',) after GIVEUP anchors that made no progress:
        the anchor it was started for is gone (from epoch 36 a base can move, e.g. by two cells, and every leaf near it
        then touches the old one, a stop), and the caller starts afresh."""
        node = None
        fails = 0
        while True:
            if depth and fails >= GIVEUP: return ('giveup',)
            if s.t >= tmax: return ('tmax',)
            if node is None:
                r = s.find_leaf(stops, tmax)
                if r[0] == 'at': return ('stop', r[1], None)
                if r[0] != 'leaf': continue
                node = s.add(leaf(r[1]))
            nb0 = s.nbatch[node]
            r = s.phase(node, stops, tmax)
            if r[0] == 'stop': return ('stop', r[1], node)
            if r[0] != 'tmax' and node[0] == 'P' and s.nbatch[node] == nb0 and node in s.from_exc:
                # a pair made from a long leaf tick that never batched: go back to the leaf (as py/accel.py
                # does, with long direct ticks) and stop making pairs from it until the next rebuild
                if s.verbose: s.log('pair %s made no progress: back to %s' % (name(node), name(node[1])))
                s.noexc.add(node[1]); node = node[1]; fails += 1; continue
            if r[0] == 'tmax': return r
            if r[0] == 'excursion' and node[0] == 'L' and r[1] is not None and MAXLEVEL >= 2 and r[1] != node[1]:
                node = s.add(pair(node, s.add(leaf(r[1])))); s.seen[node] = 0; s.from_exc.add(node)
                continue
            if r[0] in ('stuck', 'lost') and node[0] == 'L' and not s.nbatch[node]:
                if s.verbose: s.log('leaf %s %s without a batch: skipped until the next rebuild' % (name(node), r[0]))
                s.noleaf.add(node); node = None; fails += 1; continue
            if r[0] == 'stuck' and node[0] == 'L' and s.nbatch[node] == nb0:
                # a leaf whose ticks never batch (from epoch 36 the most frequent tick start can be a low L digit
                # of the real base, whose carries move the tick start): try the next most frequent one
                s.noleaf.add(node)
            if r[0] == 'excursion' and node[0] == 'P' and r[1] is not None and node not in s.noexc \
                    and leaf(r[1]) not in leaves(node) and 1 + level(node) <= MAXLEVEL:
                # a long tick of a leaf inside this pair, spent at another base: the pair and that base take turns
                if s.verbose: s.log('excursion of %s to %s at %s' % (name(node), r[1], sci(s.t)))
                node = s.add(pair(node, s.add(leaf(r[1])))); s.seen[node] = 0; s.from_exc.add(node); s.from_pexc.add(node)
                continue
            if r[0] == 'stuck' or depth >= MAXDEPTH or r[1] is None:
                node = None; continue
            if s.verbose: s.log('phase %s lost at %s (tick start %s): nested drive' % (name(node), sci(s.t), r[1]))
            nl0 = set(s.noleaf)
            sub = s.drive(stops | {node}, tmax, depth + 1)
            if sub[0] == 'tmax': return sub
            if sub[0] == 'giveup':
                if s.verbose: s.log('nested drive for %s gave up at %s: starting afresh' % (name(node), sci(s.t)))
                s.noleaf = nl0; node = None; fails += 1; continue
            if sub[1] & stops: return ('stop', sub[1], node)
            if sub[2] is None or node not in sub[1]:
                node = None; continue
            if 1 + max(level(node), level(sub[2])) > MAXLEVEL or leaves(node) & leaves(sub[2]):
                node = None; continue
            node = s.add(pair(node, sub[2])); s.seen[node] = 0

    def run(s, tmax):
        sys.setrecursionlimit(10000)
        try: s.drive(set(), tmax)
        except Halt as h: return ('HALT', h.args[0])
        return ('DONE', s.t)


def main():
    if len(sys.argv) >= 4 and sys.argv[1] in ('run', 'tape'):
        t, z, W = sys.argv[2].split()[:3]
        a = Nest(verbose=(sys.argv[1] == 'run'))
        a.load_event(int(t), int(z), W)
        t0 = a.t
        if sys.argv[1] == 'run' and len(sys.argv) > 4: a.evf = open(sys.argv[4], 'w')
        tw = time.time()
        res = a.run(t0 + int(float(sys.argv[3])))
        print(res[0], 'steps +%d (%s in all), events %d, end visits %d (%s), anchors %d (deepest level %d), %s, %.1fs'
              % (a.t - t0, sci(a.t, 4), len(a.events), len(a.edges), dict(Counter(e[1] for e in a.edges)), len(a.nodes),
                 max((level(n) for n in a.nodes), default=0), dict(a.stats), time.time() - tw))
        if sys.argv[1] == 'tape':
            lo, hi = a.ones_range()
            with open(sys.argv[4], 'w') as f:
                f.write('%d %d %s %s %d\n' % (a.t - t0, a.h - lo, 'ABCDEF'[a.q], ''.join(str(a.get(p)) for p in range(lo, hi + 1)), lo))
    else:
        print(__doc__); sys.exit(2)


if __name__ == '__main__':
    main()
