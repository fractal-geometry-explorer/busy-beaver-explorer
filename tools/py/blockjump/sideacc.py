"""Exact accelerated simulator: a hub window W and two sides cut into blocks; every block's run under the stream of
visits it receives is computed until it repeats (content, position in the stream), assuming the side further out
returns the head in the state seen on a real excursion; every such assumption is checked at the next level, and a
jump stops before the first visit where one fails.  Everything is exact: the result is the machine's configuration."""
import sys
from collections import defaultdict
sys.setrecursionlimit(10000)
def parse(m):
    """standard text format, two symbols; any number of states; '---' (or a missing target) is a halt"""
    T = {}
    for s, blk in enumerate(m.split('_')):
        for r in range(2):
            x = blk[3*r:3*r+3]
            T[(s, r)] = None if (len(x) < 3 or x[2] in '-Z' or ord(x[2]) - 65 >= len(m.split('_'))) else \
                (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
    return T
# The machine is module state, changed in place by set_machine so that `from sideacc import *` sees it.
T = {}
TS = {+1: {}, -1: {}}   # side tables: move +1 = outward
WATCH = set()           # transitions counted as "near misses" (default: every transition into a state with a halt)
MSTR = [None]
def set_machine(m, watch=None):
    """watch: None (default set), '' (nothing), or names like 'E1,D0' (state letter, symbol read)."""
    t = parse(m); T.clear(); T.update(t)
    TS[+1].clear(); TS[+1].update(t)
    TS[-1].clear(); TS[-1].update({k: (None if v is None else (v[0], -v[1], v[2])) for k, v in t.items()})
    WATCH.clear()
    if watch is None:
        hs = {s for (s, r), v in t.items() if v is None}
        WATCH.update(k for k, v in t.items() if v is not None and v[2] in hs)
    elif watch:
        WATCH.update((ord(x[0]) - 65, int(x[1])) for x in watch.split(','))
    MSTR[0] = m; _memo.clear()
def sname(s): return chr(65 + s)
CAP = 10**5
BUDGET = [0]
BUDGET_MAX = 4 * 10**6

class Anom(Exception):
    pass

class Tape:
    def __init__(self):
        self.L = []   # cells left of 0: L[i] = cell -(i+1)
        self.R = []   # cells 0,1,2...
        self.pos = 0; self.st = 0; self.t = 0; self.e1 = 0
    def get(self, p):
        if p >= 0:
            return self.R[p] if p < len(self.R) else 0
        p = -p - 1
        return self.L[p] if p < len(self.L) else 0
    def set(self, p, v):
        if p >= 0:
            while p >= len(self.R): self.R.append(0)
            self.R[p] = v
        else:
            p = -p - 1
            while p >= len(self.L): self.L.append(0)
            self.L[p] = v
    def lo(self): return -len(self.L)
    def hi(self): return len(self.R) - 1
    def run(self, n, stop=None):
        """direct steps; returns 'HALT' on halt"""
        for _ in range(n):
            r = self.get(self.pos)
            tr = T[(self.st, r)]
            if tr is None:
                return 'HALT'
            if (self.st, r) in WATCH:
                self.e1 += 1
                if hasattr(self, 'e1log'):
                    self.e1log.append((self.t, self.pos - self.lo(), ''.join(str(self.get(q)) for q in range(self.pos - 12, self.pos)) + '[' + ''.join(str(self.get(q)) for q in range(self.pos, self.pos + 13))))
            self.set(self.pos, tr[0]); self.pos += tr[1]; self.st = tr[2]; self.t += 1
            if stop and stop(self): return 'STOP'
        return None
    def string(self):
        return ''.join(str(self.get(p)) for p in range(self.lo(), self.hi()+1))

# ---------------------------------------------------------------- block simulation
_memo = {}
def sim_block(side, content, q, ret):
    """head enters the block (content: tuple, inner edge first) at cell 0 in state q.  ret: dict state->state for the
    part further out (frozen per level).  Returns (content', exit state, steps, calls, e1) or raises KeyError-like NEED."""
    key = (side, content, q, id(ret))
    v = _memo.get(key)
    if v is not None and v[0] is ret:
        return v[1]
    Ts = TS[side]; c = list(content); w = len(c); p = 0; s = q; steps = 0; calls = []; e1 = 0
    while True:
        r = c[p]; tr = Ts[(s, r)]
        if tr is None:
            raise Anom('halt in block')
        if (s, r) in WATCH: e1 += 1
        c[p] = tr[0]; p += tr[1]; s = tr[2]; steps += 1
        if p < 0:
            res = (tuple(c), s, steps, tuple(calls), e1); break
        if p >= w:
            calls.append(s)
            if s not in ret:
                return ('NEED', s)
            s = ret[s]
            if s is None: raise Anom('noret')
            p = w - 1
        if steps > 20000:
            raise Anom('loop in block')
    BUDGET[0] += steps
    if BUDGET[0] > BUDGET_MAX: raise Anom('budget')
    _memo[key] = (ret, res)
    return res

def real_excursion(side, cells, start, q):
    """the head enters cells[start] (side list, inner first) in state q; run on a copy until it comes back inside
    (index < start).  Returns the state, or None if it does not come back within CAP steps."""
    Ts = TS[side]; c = dict(); p = start; s = q
    for _ in range(CAP):
        r = c.get(p, cells[p] if p < len(cells) else 0); tr = Ts[(s, r)]
        if tr is None: return None
        c[p] = tr[0]; p += tr[1]; s = tr[2]
        if p < start: return s
    return None

LEVCAP = 30000
def reduce_stream(u, v):
    if not v: return u, v
    n = len(v)
    for d in range(1, n + 1):
        if n % d == 0 and v[:d] * (n // d) == v:
            v = v[:d]; break
    while u and u[-1] == v[-1]:
        u = u[:-1]; v = v[-1:] + v[:-1]
    return u, v

class Level:
    """one block of a side under its input stream (u then v repeated)"""
    def __init__(self, side, content, u, v, retin, retout, nmax):
        self.side = side; self.u = u; self.v = v
        cont = content; cum_out = [0]; cum_st = [0]; cum_e1 = [0]; conts = [content]; outs = []
        self.anom = None    # 1-based index of the first input whose run is not trusted
        seen = {}
        self.cyc = None
        n = 0
        while n < nmax:
            if n > LEVCAP:
                self.anom = n + 1; self.reason = 'cap'; break
            # stream position of input n+1
            if n < len(u): q = u[n]; key = None
            elif v: k = (n - len(u)) % len(v); q = v[k]; key = (cont, k)
            else: break
            if key is not None:
                if key in seen:
                    s0 = seen[key]; self.cyc = (s0, n - s0); break
                seen[key] = n
            while True:
                res = None
                try:
                    res = sim_block(side, cont, q, retout)
                except Anom as e:
                    self.anom = n + 1; self.reason = str(e); break
                if res[0] == 'NEED':
                    self.need = res[1]; retout[res[1]] = self.learn(res[1])
                    continue
                break
            if self.anom: break
            c2, ex, st, calls, e1 = res
            if retin.get(q, 'unset') != ex:
                if q not in retin:      # level 0 of nothing: caller learns
                    retin[q] = ex
                else:
                    self.anom = n + 1; self.mismatch = True; self.reason = 'mismatch %s->%s expected %s' % (q, ex, retin.get(q)); break
            n += 1; cont = c2; conts.append(c2); outs.append(calls)
            cum_out.append(cum_out[-1] + len(calls)); cum_st.append(cum_st[-1] + st); cum_e1.append(cum_e1[-1] + e1)
        self.n_done = n
        self.cum_out, self.cum_st, self.cum_e1, self.conts, self.outs = cum_out, cum_st, cum_e1, conts, outs
        if self.cyc:
            s0, L = self.cyc
            self.next_u, self.next_v = reduce_stream([x for o in outs[:s0] for x in o], [x for o in outs[s0:s0+L] for x in o])
        else:
            self.next_u = [x for o in outs for x in o]; self.next_v = []
    learn = None
    def limit(self):
        """number of inputs this level can take (None = unbounded)"""
        if self.anom: return self.anom - 1
        if self.cyc: return None
        return self.n_done
    def _split(self, n):
        s0, L = self.cyc
        qq, rm = divmod(n - s0, L)
        return qq, s0 + rm
    def outcount(self, n):
        if n <= self.n_done: return self.cum_out[n]
        qq, m = self._split(n); s0, L = self.cyc
        return self.cum_out[m] + qq * (self.cum_out[s0+L] - self.cum_out[s0])
    def steps(self, n):
        if n <= self.n_done: return self.cum_st[n]
        qq, m = self._split(n); s0, L = self.cyc
        return self.cum_st[m] + qq * (self.cum_st[s0+L] - self.cum_st[s0])
    def e1(self, n):
        if n <= self.n_done: return self.cum_e1[n]
        qq, m = self._split(n); s0, L = self.cyc
        return self.cum_e1[m] + qq * (self.cum_e1[s0+L] - self.cum_e1[s0])
    def content(self, n):
        if n <= self.n_done: return self.conts[n]
        qq, m = self._split(n); return self.conts[m]
    def inidx(self, k):
        """smallest n with outcount(n) >= k (None if never)"""
        if k <= 0: return 0
        tot = self.cum_out[self.n_done]
        if k <= tot or not self.cyc:
            if k > tot: return None
            lo, hi = 0, self.n_done
            while lo < hi:
                mid = (lo + hi) // 2
                if self.cum_out[mid] >= k: hi = mid
                else: lo = mid + 1
            return lo
        s0, L = self.cyc; per = self.cum_out[s0+L] - self.cum_out[s0]
        if per == 0: return None
        base = self.cum_out[s0]
        qq = (k - base - 1) // per          # full cycles before the one containing output k
        rem = k - base - qq * per            # 1..per within the cycle
        lo, hi = s0, s0 + L
        while lo < hi:
            mid = (lo + hi) // 2
            if self.cum_out[mid] - base >= rem: hi = mid
            else: lo = mid + 1
        return lo + qq * L

class SideChain:
    def __init__(self, side, cells, w, u, v, retin, nmax, maxlev=400):
        widths = w if isinstance(w, list) else []
        wdef = w if isinstance(w, int) else 12
        self.widths = []
        """cells: inner first.  u,v: input stream of the side.  retin: the returns the hub assumed (checked here)."""
        self.side = side; self.w = w; self.levels = []
        cells = list(cells)
        def mk(start, w, u, v, rin, N):
            while len(cells) < start + w: cells.append(0)
            content = tuple(cells[start:start+w])
            rout = {}
            def learn(q, e=start+w):
                while len(cells) < e + 64: cells.append(0)
                return real_excursion(side, cells, e, q)
            Lv = Level.__new__(Level); Lv.learn = learn; Lv.__init__(side, content, u, v, rin, rout, N)
            lim = Lv.limit(); n_here = N if lim is None else min(N, lim)
            return Lv, rout, Lv.outcount(n_here)
        def wfor(j): return widths[j] if j < len(widths) else wdef
        INF = float('inf')
        j = 0; N = nmax; rin = retin; start = 0
        while True:
            w = wfor(j)
            Lv, rout, N2 = mk(start, w, u, v, rin, N)
            if N2 > 0 and (Lv.next_u or Lv.next_v):
                Ln, _, _ = mk(start + w, wfor(j + 1), Lv.next_u, Lv.next_v, rout, N2)
                if Ln.anom is not None and (getattr(Ln, 'mismatch', False) or getattr(Ln, 'reason', '') in ('loop in block', 'noret')):
                    def score(L0, L1):
                        own = L0.anom if L0.anom is not None else INF
                        if L1 is None or L1.anom is None: return own
                        ix = L0.inidx(L1.anom)
                        return min(own, INF if ix is None else ix)
                    best = (score(Lv, Ln), w, Lv, rout, N2)
                    for w2 in range(6, 49):
                        if w2 == w: continue
                        L0, r0, M2 = mk(start, w2, u, v, rin, N)
                        L1 = None
                        if M2 > 0 and (L0.next_u or L0.next_v):
                            L1, _, _ = mk(start + w2, wfor(j + 1), L0.next_u, L0.next_v, r0, M2)
                        sc = score(L0, L1)
                        if sc > best[0]: best = (sc, w2, L0, r0, M2)
                    _, w, Lv, rout, N2 = best
            self.widths.append((start, w)); self.levels.append(Lv)
            N = N2
            if N == 0 or (not Lv.next_u and not Lv.next_v): break
            u, v, rin = Lv.next_u, Lv.next_v, rout
            j += 1; start += w
            if j >= maxlev: raise Anom('too many levels')
        self.cells = cells
        # safe number of level-0 inputs
        A = None
        for Lv in reversed(self.levels):
            own = Lv.anom
            via = None if A is None else Lv.inidx(A)
            cands = [x for x in (own, via) if x is not None]
            A = min(cands) if cands else None
        self.first_bad = A   # 1-based level-0 input index of the first untrusted input (None: none up to nmax)
    def materialize(self, n0):
        cells = list(self.cells); steps = 0; e1 = 0; N = n0
        for j, Lv in enumerate(self.levels):
            if N == 0: break
            st0, w = self.widths[j]
            cells[st0:st0+w] = list(Lv.content(N))
            steps += Lv.steps(N); e1 += Lv.e1(N)
            N = Lv.outcount(N)
        assert N == 0, 'materialize past analysed levels'
        return cells, steps, e1
