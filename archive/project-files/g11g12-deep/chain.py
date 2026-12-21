"""chain: an exact accelerated simulator for two-symbol Turing machines whose run is a shuttle around a pivot with
counters on both sides ("transducer chain" engine).

Model.  The tape is cut into a CORE (cells b-cl .. b+cr around a pivot b) and two CHAINS of blocks of w cells going
outwards on each side.  Assumption, checked at every use: when the head leaves a block (or the core) outwards in state
s, it comes back in a state rho(s) that depends only on s and on the boundary, not on the contents further out.
Under it the core is a finite system: it is eventually periodic and emits, per period, a fixed word of exit states
to each side.  Each block is a finite transducer: it reads the word of states arriving from inside (one excursion per
symbol), changes its cells, and writes the word of states it sends outwards.  Words are hash-consed ropes with power
nodes Pow(w, n) (n a Python int), and a block processes Pow(w, n) by finding the cycle of its contents under w, so a
counter of any length is processed in time polynomial in its number of digits.

Every response is checked: block k+1 must answer each symbol s with the rho(s) that block k assumed.  A chunk of n
core periods is processed on a copy; on any failure (wrong response, halt, runaway excursion) it is retried with
fewer periods, and a failure at a single period falls back to plain simulation of the whole tape, after which the
pivot is chosen again and the chains are rebuilt.  At the end of every chunk the whole tape is materialised exactly
(core plus all block contents) and the step count is exact.

usage: python3 chain.py MACHINE TMAX [--cl 4 --cr 4 --w 2 --snap FILE --every 1.0 --check]
"""
import sys, time
from collections import Counter
sys.setrecursionlimit(100000)

def table(m):
    T = []
    for s in m.split('_'):
        row = []
        for r in (0, 1):
            t = s[3*r:3*r+3]
            row.append(None if t[2] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65))
        T.append(row)
    return T

import os as _os
_HARD_MEM = float(_os.environ.get('CHAIN_HARD_MEM', '12.5e9'))
_PCALLS = 0

class Trouble(Exception):
    pass

class NeedRho(Exception):
    def __init__(s, k, q):
        s.k = k; s.q = q

# ---------------- ropes ----------------
K_EMPTY, K_SYM, K_CAT, K_POW = 0, 1, 2, 3
P1 = (1 << 61) - 1; P2 = (1 << 89) - 1; B1 = 1000003; B2 = 998244353

_INV = {}
def _geo(r, n, P):
    """1 + r + ... + r^(n-1) mod P  (P prime): (r^n - 1)/(r - 1), using the builtin modular pow"""
    r %= P
    if r == 1: return n % P
    key = (r, P); inv = _INV.get(key)
    if inv is None:
        if len(_INV) > 1 << 20: _INV.clear()
        inv = _INV[key] = pow(r - 1, -1, P)
    return (pow(r, n, P) - 1) * inv % P

class Ropes:
    """hash-consed words.  Words are interned by their CONTENT (two polynomial hashes and the length), not by their
    structure, so two different trees for the same word get one id and share every memo entry."""
    def __init__(s):
        s.kind = [K_EMPTY]; s.a = [0]; s.b = [0]; s.n = [0]; s.len = [0]; s.ix = {}
        s.h1 = [0]; s.h2 = [0]; s.p1 = [1]; s.p2 = [1]
        s.rt = [0]; s.rc = [0]   # word = rt^rc (rt primitive as far as known)
    def _mk(s, key, kind, a, b, n, ln, h1, h2, p1, p2):
        i = s.ix.get(key)
        if i is None:
            i = len(s.kind); s.ix[key] = i
            s.kind.append(kind); s.a.append(a); s.b.append(b); s.n.append(n); s.len.append(ln)
            s.h1.append(h1); s.h2.append(h2); s.p1.append(p1); s.p2.append(p2)
            if kind == K_POW: s.rt.append(s.rt[a]); s.rc.append(s.rc[a] * n)
            else: s.rt.append(i); s.rc.append(1)
        return i
    def sym(s, q):
        return s._mk((q + 1, q + 1, 1), K_SYM, q, 0, 1, 1, q + 1, q + 1, B1, B2)
    def cat(s, x, y):
        if x == 0: return y
        if y == 0: return x
        if s.rt[x] == s.rt[y]:
            return s.pow(s.rt[x], s.rc[x] + s.rc[y])
        h1 = (s.h1[x] * s.p1[y] + s.h1[y]) % P1; h2 = (s.h2[x] * s.p2[y] + s.h2[y]) % P2
        ln = s.len[x] + s.len[y]
        return s._mk((h1, h2, ln), K_CAT, x, y, 1, ln, h1, h2, s.p1[x] * s.p1[y] % P1, s.p2[x] * s.p2[y] % P2)
    def pow(s, x, n):
        if n == 0 or x == 0: return 0
        if n == 1: return x
        if s.rc[x] > 1: return s.pow(s.rt[x], s.rc[x] * n)
        pc = s.__dict__.setdefault('pc', {})
        v = pc.get((x, n))
        if v is not None: return v
        if len(pc) > 200000: pc.clear()   # bounded: the words themselves are interned anyway
        v = pc[(x, n)] = s._pow(x, n)
        return v
    def _pow(s, x, n):
        h1 = s.h1[x] * _geo(s.p1[x], n, P1) % P1; h2 = s.h2[x] * _geo(s.p2[x], n, P2) % P2
        ln = s.len[x] * n
        return s._mk((h1, h2, ln), K_POW, x, 0, n, ln, h1, h2, pow(s.p1[x], n, P1), pow(s.p2[x], n, P2))
    def sym_of(s, r, i):
        """symbol number i of rope r"""
        while True:
            k = s.kind[r]
            if k == K_SYM: return s.a[r]
            if k == K_CAT:
                la = s.len[s.a[r]]
                if i < la: r = s.a[r]
                else: i -= la; r = s.b[r]
            else:
                r = s.a[r]; i %= s.len[r]
    def seq(s, syms):
        r = 0
        for q in syms: r = s.cat(r, s.sym(q))
        return r
    def cats(s, parts):
        # balanced concatenation
        parts = [p for p in parts if p]
        if not parts: return 0
        while len(parts) > 1:
            parts = [s.cat(parts[i], parts[i+1]) if i + 1 < len(parts) else parts[i] for i in range(0, len(parts), 2)]
        return parts[0]

def prefix(R, r, p):
    if p <= 0: return 0
    if p >= R.len[r]: return r
    k = R.kind[r]
    if k == K_CAT:
        la = R.len[R.a[r]]
        if p <= la: return prefix(R, R.a[r], p)
        return R.cat(R.a[r], prefix(R, R.b[r], p - la))
    x = R.a[r]; lx = R.len[x]
    full, rem = divmod(p, lx)
    return R.cat(R.pow(x, full), prefix(R, x, rem))

# ---------------- chain engine ----------------
class Side:
    """One chain.  blocks[k] = tuple of w cells, inner to outer.  rho[k] = responses at the outer edge of block k
    (rho[-1] is kept in core_rho).  out_dir = +1 if a move of the machine by +1 goes outwards on this side."""
    def __init__(s, eng, name, out_dir, blocks):
        s.e = eng; s.name = name; s.od = out_dir; s.blocks = list(blocks)
        s.rho = [dict() for _ in blocks]; s.memo = [dict() for _ in blocks]; s.lazy = False
    def ensure(s, k):
        while len(s.blocks) <= k:
            s.blocks.append((0,) * s.e.w); s.rho.append(dict()); s.memo.append(dict())
    def inner_rho(s, k):
        return s.e.core_rho[s.name] if k == 0 else s.rho[k - 1]
    def probe(s, k, q, depth=0, blocks=None):
        """response of block k (current contents, not committed) to an excursion entering in state q"""
        if depth > 400: raise Trouble('probe depth')
        s.ensure(k)
        if blocks is None: blocks = s.blocks
        cells = list(blocks[k]) if k < len(blocks) else [0] * s.e.w; w = len(cells); i = 0; T = s.e.T; n = 0
        while True:
            tr = T[q][cells[i]]
            if tr is None: raise Trouble('halt in probe')
            cells[i] = tr[0]; q = tr[2]; i += 1 if tr[1] == s.od else -1; n += 1
            if n > 10**6: raise Trouble('probe runaway')
            if i == w:
                r = s.rho[k].get(q)
                if r is None:
                    r = s.probe(k + 1, q, depth + 1, blocks); s.rho[k][q] = r
                q = r; i = w - 1
            elif i < 0:
                return q
    def excursion(s, k, c, q):
        cells = list(c); w = len(cells); i = 0; T = s.e.T; n = 0; out = []
        q0 = q
        while True:
            tr = T[q][cells[i]]
            if tr is None: raise Trouble('halt')
            cells[i] = tr[0]; q = tr[2]; i += 1 if tr[1] == s.od else -1; n += 1
            if n > 10**6: raise Trouble('runaway')
            if i == w:
                out.append(q)
                r = s.rho[k].get(q)
                if r is None:
                    if s.lazy: raise NeedRho(k, q)
                    if getattr(s, 'noprobe', False):
                        if not getattr(s, 'guess', False): raise Trouble('rho unknown %s block %d' % (s.name, k))
                        # a guess from the present contents: safe, because block k+1 checks every response it is
                        # assumed to give when it processes this symbol (a wrong guess ends in Trouble there)
                        try:
                            r = s.probe(k + 1, q)
                        except Trouble:
                            raise Trouble('rho unknown %s block %d' % (s.name, k))
                    else:
                        r = s.probe(k + 1, q)
                    s.rho[k][q] = r
                q = r; i = w - 1
            elif i < 0:
                ir = s.inner_rho(k)
                if ir.get(q0) != q:
                    raise Trouble('response %s block %d: %s->%s, assumed %s' % (s.name, k, 'ABCDEF'[q0], 'ABCDEF'[q], ir.get(q0)))
                return tuple(cells), s.e.R.seq(out), n
    def process(s, k, c, r):
        """(new contents, output rope, steps) of block k with contents c reading rope r"""
        R = s.e.R
        if r == 0: return c, 0, 0
        key = (c, r); m = s.memo[k]
        v = m.get(key)
        if v is not None: return v
        global _PCALLS
        _PCALLS += 1
        if _PCALLS % 200000 == 0 and _HARD_MEM:
            try: rss = int(open('/proc/self/statm').read().split()[1]) * 4096
            except Exception: rss = 0
            if rss > _HARD_MEM: raise Trouble('memory guard (right side)')
        kd = R.kind[r]
        if kd == K_SYM:
            v = s.excursion(k, c, R.a[r])
        elif kd == K_CAT:
            c1, o1, t1 = s.process(k, c, R.a[r])
            c2, o2, t2 = s.process(k, c1, R.b[r])
            v = (c2, R.cat(o1, o2), t1 + t2)
        else:
            x = R.a[r]; n = R.n[r]
            seen = {c: 0}; cs = [c]; outs = []; ts = []
            cur = c; i = 0
            while i < n:
                c2, o, t = s.process(k, cur, x)
                outs.append(o); ts.append(t); i += 1; cur = c2
                if i == n: break
                if cur in seen:
                    mu = seen[cur]; lam = i - mu
                    rem = n - i
                    full, part = divmod(rem, lam)
                    cyc = R.cats(outs[mu:mu+lam]); tc = sum(ts[mu:mu+lam])
                    tail = R.cats(outs[mu:mu+part]); tt = sum(ts[mu:mu+part])
                    out = R.cats([R.cats(outs), R.pow(cyc, full), tail])
                    v = (cs[mu + part], out, sum(ts) + tc * full + tt)
                    break
                seen[cur] = i; cs.append(cur)
            else:
                pass
            if v is None:
                v = (cur, R.cats(outs), sum(ts))
        m[key] = v
        return v
    def run_lazy(s, r, blocks=None, k0=0):
        """like run, but a response rho_k(q) that is not known yet is learned from the contents block k+1 really has
        when the first such symbol arrives (found by bisection on the input of block k)."""
        from chain import NeedRho
        R = s.e.R
        blocks = list(s.blocks if blocks is None else blocks); total = 0; k = k0
        s.lazy = True
        try:
            while r:
                s.ensure(k)
                while len(blocks) <= k: blocks.append((0,) * s.e.w)
                while True:
                    try:
                        c, out, t = s.process(k, blocks[k], r); break
                    except NeedRho as e:
                        if e.k != k: raise Trouble('needrho mismatch')
                        lo, hi = 0, R.len[r]
                        while lo < hi:
                            mid = (lo + hi + 1) // 2
                            try: s.process(k, blocks[k], prefix(R, r, mid)); lo = mid
                            except NeedRho: hi = mid - 1
                        c1, o1, _ = s.process(k, blocks[k], prefix(R, r, lo))
                        # the excursion of symbol lo sends q out after the outputs o1 and part of its own; run the
                        # rest of the chain on o1, then simulate the failing excursion's partial outputs by probing
                        after, _ = s.run_lazy(o1, blocks, k + 1)
                        s.lazy = True
                        part = s.partial_out(k, c1, R.sym_of(r, lo), e.q)
                        after2, _ = s.run_lazy(R.seq(part), after, k + 1) if part else (after, 0)
                        s.lazy = True
                        resp = s.probe(k + 1, e.q, 0, after2)
                        s.rho[k][e.q] = resp
                blocks[k] = c; total += t; r = out; k += 1
                if k > 5000: raise Trouble('chain too long')
        finally:
            s.lazy = False
        return blocks, total
    def partial_out(s, k, c, q, qneed):
        """outputs an excursion of block k from contents c, entered in q, sends before it first sends qneed with an
        unknown response (all earlier responses known)"""
        cells = list(c); w = len(cells); i = 0; T = s.e.T; out = []
        while True:
            tr = T[q][cells[i]]
            cells[i] = tr[0]; q = tr[2]; i += 1 if tr[1] == s.od else -1
            if i == w:
                r = s.rho[k].get(q)
                if r is None: return out
                out.append(q); q = r; i = w - 1
            elif i < 0:
                raise Trouble('partial_out returned')
    def run(s, r):
        """process rope r through the whole chain; returns (new blocks, steps).  Does not commit."""
        blocks = list(s.blocks); total = 0; k = 0
        while r:
            s.ensure(k)
            if k >= len(blocks): blocks.append((0,) * s.e.w)
            c, r, t = s.process(k, blocks[k], r)
            blocks[k] = c; total += t; k += 1
            if k > 5000: raise Trouble('chain too long')
        return blocks, total

class Engine:
    def __init__(s, m, cl=4, cr=4, w=2, log=print):
        s.m = m; s.T = table(m); s.cl = cl; s.cr = cr; s.w = w; s.log = log
        s.tape = {}; s.h = 0; s.q = 0; s.t = 0
        s.R = Ropes(); s.direct = 0; s.chunks = 0; s.fails = 0; s.rebuilds = 0
        s.halted = None; s.why = Counter()
    # ---- plain simulation on the dict tape
    def dstep(s, n):
        T = s.T; tape = s.tape; h = s.h; q = s.q
        for _ in range(n):
            r = tape.get(h, 0); tr = T[q][r]
            if tr is None:
                s.h, s.q = h, q; s.halted = s.t + 1; raise Trouble('HALT')
            if tr[0]: tape[h] = 1
            elif r: del tape[h]
            h += tr[1]; q = tr[2]; s.t += 1
        s.h, s.q = h, q; s.direct += n
    def pick_pivot(s, n):
        cnt = Counter(); T = s.T; tape = s.tape; h = s.h; q = s.q
        for _ in range(n):
            r = tape.get(h, 0); tr = T[q][r]
            if tr is None:
                s.h, s.q = h, q; s.halted = s.t + 1; raise Trouble('HALT')
            if tr[0]: tape[h] = 1
            elif r: del tape[h]
            h += tr[1]; q = tr[2]; s.t += 1; cnt[h] += 1
        s.h, s.q = h, q; s.direct += n
        # the window of cl+cr+1 cells holding most of the head's time
        best = None
        for p in cnt:
            v = sum(cnt.get(x, 0) for x in range(p - s.cl, p + s.cr + 1))
            if best is None or v > best[0]: best = (v, p)
        return best[1]
    def build(s, b):
        s.b = b; s.core = [s.tape.get(x, 0) for x in range(b - s.cl, b + s.cr + 1)]
        s.core_rho = {'L': {}, 'R': {}}
        lo = min(s.tape) if s.tape else b; hi = max(s.tape) if s.tape else b
        w = s.w
        Lb = []; x = b - s.cl - 1
        while x >= lo:
            Lb.append(tuple(s.tape.get(x - i, 0) for i in range(w))); x -= w
        Rb = []; x = b + s.cr + 1
        while x <= hi:
            Rb.append(tuple(s.tape.get(x + i, 0) for i in range(w))); x += w
        s.L = Side(s, 'L', -1, Lb); s.Rs = Side(s, 'R', +1, Rb)
        s.R = Ropes()
    def materialise(s):
        tape = {}
        for i, v in enumerate(s.core):
            if v: tape[s.b - s.cl + i] = 1
        x = s.b - s.cl - 1
        for c in s.L.blocks:
            for i, v in enumerate(c):
                if v: tape[x - i] = 1
            x -= s.w
        x = s.b + s.cr + 1
        for c in s.Rs.blocks:
            for i, v in enumerate(c):
                if v: tape[x + i] = 1
            x += s.w
        return tape
    def core_cycle(s, cpos, cq, cells):
        """run the core under the assumed responses from (cells, cpos, cq) to its cycle.
        returns (prefix, cycle) each as (left syms, right syms, steps), and the config at the cycle start."""
        T = s.T; n = len(cells); cells = list(cells); i = cpos; q = cq
        seen = {}; L = []; Rr = []; steps = 0; marks = []
        Lr = s.core_rho['L']; Rrho = s.core_rho['R']
        while True:
            key = (tuple(cells), i, q)
            if key in seen:
                j = seen[key]; l0, r0, t0 = marks[j]
                return (L[:l0], Rr[:r0], t0), (L[l0:], Rr[r0:], steps - t0), (cells, i, q)
            seen[key] = len(marks); marks.append((len(L), len(Rr), steps))
            tr = T[q][cells[i]]
            if tr is None: raise Trouble('halt in core')
            cells[i] = tr[0]; q = tr[2]; i += tr[1]; steps += 1
            if len(marks) > 2 * 10**6: raise Trouble('core too long')
            if i < 0:
                L.append(q); r = Lr.get(q)
                if r is None: r = s.L.probe(0, q); Lr[q] = r
                q = r; i = 0
            elif i >= n:
                Rr.append(q); r = Rrho.get(q)
                if r is None: r = s.Rs.probe(0, q); Rrho[q] = r
                q = r; i = n - 1
    def core_run(s, cells, i, q, nsteps):
        """run the core nsteps steps (assumed responses); returns cells, i, q, left syms, right syms"""
        T = s.T; n = len(cells); cells = list(cells); L = []; Rr = []
        Lr = s.core_rho['L']; Rrho = s.core_rho['R']
        for _ in range(nsteps):
            tr = T[q][cells[i]]
            if tr is None: raise Trouble('halt in core')
            cells[i] = tr[0]; q = tr[2]; i += tr[1]
            if i < 0:
                L.append(q); q = Lr[q]; i = 0
            elif i >= n:
                Rr.append(q); q = Rrho[q]; i = n - 1
        return cells, i, q, L, Rr
    def try_chunk(s, nper):
        """advance by the prefix plus nper core periods, or by a partial period count; commit on success"""
        R = s.R
        cells = s.core; i = s.h - (s.b - s.cl); q = s.q
        pre, cyc, cfg = s.core_cycle(i, q, cells)
        Lw = R.cats([R.seq(pre[0]), R.pow(R.seq(cyc[0]), nper)])
        Rw = R.cats([R.seq(pre[1]), R.pow(R.seq(cyc[1]), nper)])
        steps = pre[2] + cyc[2] * nper
        # core end config: cycle start config (cycle returns to it)
        Lbl, tl = s.L.run(Lw)
        Rbl, tr = s.Rs.run(Rw)
        # commit
        s.L.blocks = Lbl; s.Rs.blocks = Rbl
        for side in (s.L, s.Rs):
            while len(side.rho) < len(side.blocks): side.rho.append(dict()); side.memo.append(dict())
        s.core = list(cfg[0]); s.h = s.b - s.cl + cfg[1]; s.q = cfg[2]
        s.t += steps + tl + tr
        s.chunks += 1
        return cyc[2] > 0
    def enter_engine(s):
        b = s.pick_pivot(20000)
        # run directly until the head is inside the window
        k = 0
        while not (b - s.cl <= s.h <= b + s.cr):
            s.dstep(1); k += 1
            if k > 10**6: return False
        s.tape_snapshot_ok = True
        s.build(b); s.rebuilds += 1
        return True
    def leave_engine(s):
        s.tape = s.materialise()
    def run(s, tmax, report=None, every=None):
        mode_engine = False; nper = 1; nextrep = 0.0
        t0 = time.time()
        while s.t < tmax:
            if not mode_engine:
                try:
                    s.dstep(5000)
                    mode_engine = s.enter_engine(); nper = 1
                except Trouble as e:
                    if s.halted: return 'HALT'
                    raise
                continue
            snap = (list(s.core), s.h, s.q, s.t, list(s.L.blocks), list(s.Rs.blocks))
            try:
                s.try_chunk(nper)
                nper *= 4
                if report and time.time() - t0 >= nextrep:
                    report(s); nextrep = time.time() - t0 + (every or 1e9)
            except Trouble as e:
                s.core, s.h, s.q, s.t, s.L.blocks, s.Rs.blocks = snap
                s.fails += 1; s.why[str(e)[:60]] += 1
                if nper > 1:
                    nper //= 4
                    continue
                # fall back to plain simulation
                s.leave_engine(); mode_engine = False
                try:
                    s.dstep(20000)
                except Trouble:
                    if s.halted: return 'HALT'
                    raise
        if mode_engine: s.leave_engine()
        return 'T'

def rle(tape, h, q):
    if not tape: return 'blank'
    lo = min(min(tape), h); hi = max(max(tape), h)
    out = []
    x = lo
    while x <= hi:
        if x == h:
            out.append('%s>%d' % ('ABCDEF'[q], tape.get(x, 0))); x += 1; continue
        v = tape.get(x, 0); n = 0
        while x <= hi and x != h and tape.get(x, 0) == v: n += 1; x += 1
        out.append(str(v) if n == 1 else '%d^%d' % (v, n))
    return ' '.join(out)

if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('machine'); ap.add_argument('tmax', type=float)
    ap.add_argument('--cl', type=int, default=4); ap.add_argument('--cr', type=int, default=4)
    ap.add_argument('--w', type=int, default=2); ap.add_argument('--every', type=float, default=5.0)
    a = ap.parse_args()
    e = Engine(a.machine, a.cl, a.cr, a.w)
    t0 = time.time()
    def rep(s):
        print('t=%.4g chunks=%d fails=%d rebuilds=%d direct=%d L=%d R=%d %.1fs' %
              (s.t, s.chunks, s.fails, s.rebuilds, s.direct, len(s.L.blocks), len(s.Rs.blocks), time.time() - t0), flush=True)
    res = e.run(int(a.tmax), rep, a.every)
    rep(e)
    print(res, e.halted)
