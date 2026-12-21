"""chain2: exact accelerated simulator for shuttles with an ACTIVE left side and a PASSIVE right side.

Cut of the tape: a core (cells b-cl .. b+cr), the left side as blocks 1, 2, ... of w cells going left, the right side
as blocks of w cells going right.

* Right side (passive): a chain of finite transducers (chain.Side).  Assumption, checked at every symbol: an excursion
  into the right side entering in state s comes back in a state rho(s) that does not depend on the contents.
* Left side (active), hashlife style: region j = core + left blocks 1..j.  oracle(j, contents, q) = run the region
  from the head entering its outer (left) edge in state q until the head leaves it there again; the right edge of the
  core reflects with rho and records the states sent right (a rope).  Memoised on (j, hash-consed contents, q); a
  region's oracle uses the oracles of the region one level smaller, so a counter with d digits costs about d oracle
  computations per new digit.
* The top level always runs until the head reaches blank cells at the left end (a frontier visit): every frontier
  visit is one event of the run.  After each one the right chain processes the rope; if it fails (a response that is
  not rho(s), or a halt), the failing symbol is found by bisection, the left side is replayed exactly up to that
  symbol, the tape is materialised and plain simulation takes over for a while, then the cut is rebuilt.

Everything is exact (Python integers).  The tape at every event is exact and can be compared with tools/c/tapeat.c.
usage: python3 chain2.py MACHINE TMAX [--cl 4 --cr 4 --w 2 --mirror --events FILE]
"""
import sys, time
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from chain import table, Trouble, Ropes, Side, K_SYM, K_CAT, K_POW, K_EMPTY
sys.setrecursionlimit(200000)

def mirror(m):
    out = []
    for s in m.split('_'):
        out.append(''.join(t if t[2] == '-' else t[0] + ('L' if t[1] == 'R' else 'R') + t[2] for t in (s[:3], s[3:])))
    return '_'.join(out)

def rope_prefix(R, r, p):
    if p <= 0: return 0
    if p >= R.len[r]: return r
    k = R.kind[r]
    if k == K_CAT:
        la = R.len[R.a[r]]
        if p <= la: return rope_prefix(R, R.a[r], p)
        return R.cat(R.a[r], rope_prefix(R, R.b[r], p - la))
    if k == K_POW:
        x = R.a[r]; lx = R.len[x]
        full, rem = divmod(p, lx)
        return R.cat(R.pow(x, full), rope_prefix(R, x, rem))
    raise ValueError

class Stop(Exception):
    def __init__(s, levels, q, steps):
        s.levels = levels; s.q = q; s.steps = steps

class Engine:
    def __init__(s, m, cl=4, cr=4, w=2, log=print):
        s.m = m; s.T = table(m); s.cl = cl; s.cr = cr; s.w = w; s.log = log
        s.tape = {}; s.h = 0; s.q = 0; s.t = 0
        s.direct = 0; s.events = []; s.fails = Counter(); s.rebuilds = 0; s.halted = None
        s.oracles = 0; s.excursions = 0; s.rho_changes = 0; s.rope_cap = 1500000; s.flushes = 0; s.rvers = {}; s.core_changes = 0; s._rv = None
    # ---------- plain simulation
    def dstep(s, n, count=None):
        T = s.T; tape = s.tape; h = s.h; q = s.q
        for _ in range(n):
            r = tape.get(h, 0); tr = T[q][r]
            if tr is None:
                s.h, s.q = h, q; s.halted = s.t + 1; raise Trouble('HALT')
            if tr[0]: tape[h] = 1
            elif r: del tape[h]
            h += tr[1]; q = tr[2]; s.t += 1
            if count is not None: count[h] += 1
        s.h, s.q = h, q; s.direct += n
    # ---------- building the cut
    def build(s, b):
        s._rv = None
        if getattr(s, 'b', None) == b:
            s.rebuild_keep(); return
        # keep the learned tables of every pivot used so far: some epochs alternate between two pivots
        if not hasattr(s, 'cache'): s.cache = {}
        if getattr(s, 'b', None) is not None and hasattr(s, 'Rs'):
            s.cache[s.b] = (s.R, s.nodes, s.ninfo, s.memo, s.core_rho, s.Rs)
        if b in s.cache and len(s.cache) <= 8:
            s.R, s.nodes, s.ninfo, s.memo, s.core_rho, s.Rs = s.cache[b]; s.b = b
            s.rebuild_keep(); s.log('cut: b=%d at t=%d (cached)' % (b, s.t)); return
        if len(s.cache) > 8: s.cache = {}
        s.b = b; w = s.w
        s.R = Ropes()
        s.nodes = {}; s.ninfo = []
        s.memo = {}
        lo = min(min(s.tape), s.h) if s.tape else s.h; hi = max(max(s.tape), s.h) if s.tape else s.h
        core = tuple(s.tape.get(x, 0) for x in range(b - s.cl, b + s.cr + 1))
        nid = s.node0(core)
        x = b - s.cl - 1; j = 0
        while x >= lo:
            j += 1
            nid = s.nodej(j, nid, tuple(s.tape.get(x - i, 0) for i in range(w))); x -= w
        s.J = j; s.top = nid
        Rb = []; x = b + s.cr + 1
        while x <= hi:
            Rb.append(tuple(s.tape.get(x + i, 0) for i in range(w))); x += w
        s.core_rho = {'R': {}, 'L': {}}
        s.Rs = Side(s, 'R', +1, Rb); s.Rs.noprobe = True; s.Rs.guess = getattr(s, 'guess_r', False)
        s.log('cut: b=%d at t=%d' % (b, s.t))
    def node0(s, core):
        key = ('c', core); i = s.nodes.get(key)
        if i is None: i = len(s.ninfo); s.nodes[key] = i; s.ninfo.append((0, None, core))
        return i
    def nodej(s, j, prev, blk):
        key = (j, prev, blk); i = s.nodes.get(key)
        if i is None: i = len(s.ninfo); s.nodes[key] = i; s.ninfo.append((j, prev, blk))
        return i
    def levels_of(s, nid):
        out = []
        while nid is not None:
            j, prev, c = s.ninfo[nid]; out.append(c); nid = prev
        return out[::-1]  # core, block1, block2, ...
    def rver(s):
        """id of the core's current right-edge response map: the left memo is keyed by it, so a map that changes
        back and forth keeps both sets of entries"""
        if s._rv is not None: return s._rv
        d = s.core_rho['R']; k = tuple(sorted(d.items()))
        v = s.rvers.get(k)
        if v is None: v = len(s.rvers); s.rvers[k] = v
        s._rv = v
        return v
    def rho_r(s, q):
        r = s.core_rho['R'].get(q)
        if r is None:
            # a guess from the right side's present contents; the right chain checks it at every use, and a wrong
            # guess ends in an exact replay and a learned answer
            s.Rs.noprobe = False
            try:
                r = s.Rs.probe(0, q)
            except Trouble:
                raise Trouble('core rho unknown')
            finally:
                s.Rs.noprobe = True
            s.core_rho['R'][q] = r; s._rv = None
        return r
    # ---------- the left side
    def core_sim(s, cells, i, q, budget):
        """simulate the core from index i (0 = leftmost) until the head leaves it to the left.
        returns (cells, exit state, steps, list of right symbols).  With a budget of right symbols, raises Stop
        when the head is about to send symbol number `budget` (0-based) into the right side."""
        T = s.T; n = len(cells); cells = list(cells); steps = 0; out = []
        while True:
            tr = T[q][cells[i]]
            if tr is None: raise Trouble('halt in core')
            cells[i] = tr[0]; q = tr[2]; i += tr[1]; steps += 1
            if i < 0:
                return tuple(cells), q, steps, out
            if i >= n:
                if budget is not None and len(out) == budget:
                    raise Stop([tuple(cells)], q, steps)
                out.append(q); q = s.rho_r(q); i = n - 1
            if steps > 10**7: raise Trouble('core runaway')
    def oracle(s, j, nid, q):
        key = (j, nid, q, s.rver())
        v = s.memo.get(key)
        if v is not None: return v
        v = s.run_level(j, nid, q, None, None)
        s.memo[key] = v; s.oracles += 1
        if s.oracles % 50000 == 0 and getattr(s, 'hard_mem', None):
            # memory guard inside an attempt: give up the attempt (nothing is committed yet); the driver flushes
            # the tables before the next one
            try:
                rss = int(open('/proc/self/statm').read().split()[1]) * 4096
            except Exception:
                rss = 0
            if rss > s.hard_mem: raise Trouble('memory guard')
        return v
    def run_level(s, j, nid, q, start, budget):
        """region j (node nid) entered from its outer edge in state q (start None), or started inside the core
        (start = core index, q the state).  Runs until the head leaves region j to the left.
        returns (new node, exit state, steps, rope).  With a budget (right symbols), may raise Stop."""
        R = s.R
        lev, prev, c = s.ninfo[nid]
        if lev == 0:
            cells, qx, st, out = s.core_sim(c, 0 if start is None else start, q, budget)
            return s.node0(cells), qx, st, R.seq(out)
        w = s.w; cells = list(c); steps = 0; ropes = []; used = 0
        T = s.T
        if start is None:
            idx = w - 1
        else:
            try:
                prev, q, st, rp = s.run_level(j - 1, prev, q, start, budget)
            except Stop as e:
                e.levels.append(tuple(cells)); raise
            steps += st; ropes.append(rp); used += R.len[rp]; idx = 0
        while True:
            if idx >= w:
                return s.nodej(j, prev, tuple(cells)), q, steps, R.cats(ropes)
            if idx < 0:
                if budget is None:
                    prev, q, st, rp = s.oracle(j - 1, prev, q)
                else:
                    v = s.oracle(j - 1, prev, q)   # memoised; cheap next to replaying it blindly
                    if used + R.len[v[3]] <= budget:
                        prev, q, st, rp = v
                    else:
                        try:
                            prev, q, st, rp = s.run_level(j - 1, prev, q, None, budget - used)
                        except Stop as e:
                            e.steps += steps
                            e.levels.append(tuple(cells)); raise
                steps += st; ropes.append(rp); used += R.len[rp]; idx = 0
                continue
            tr = T[q][cells[idx]]
            if tr is None: raise Trouble('halt in left block')
            cells[idx] = tr[0]; q = tr[2]; idx += 1 if tr[1] == -1 else -1; steps += 1
    # ---------- top level
    def event_run(s, budget=None):
        """from the current configuration (head inside the core) run to the next frontier visit.
        Returns (new top node, exit state, L steps, rope).  The new top includes one more block."""
        j = s.J; nid = s.top
        start = s.h - (s.b - s.cl)
        nid2, q, st, rp = s.run_level(j, nid, s.q, start, budget)
        return nid2, q, st, rp
    def materialise(s, levels, rblocks):
        tape = {}
        core = levels[0]
        for i, v in enumerate(core):
            if v: tape[s.b - s.cl + i] = 1
        x = s.b - s.cl - 1
        for c in levels[1:]:
            for i, v in enumerate(c):
                if v: tape[x - i] = 1
            x -= s.w
        x = s.b + s.cr + 1
        for c in rblocks:
            for i, v in enumerate(c):
                if v: tape[x + i] = 1
            x += s.w
        return tape
    def step_engine(s):
        """one event.  Returns True if committed, False if it fell back to plain simulation."""
        if len(s.R.kind) > s.rope_cap:
            # bound memory: ropes are referenced by both memo tables, so drop all three (the nodes stay valid)
            s.R = Ropes(); s.memo = {}; s.Rs.memo = [dict() for _ in s.Rs.memo]; s.flushes += 1
        R = s.R
        nid2, q, lst, rp = s.event_run()
        try:
            rbl, rst = s.Rs.run(rp)
            ok = True
        except Trouble as e:
            ok = False; s.fails[str(e)[:70]] += 1; why = str(e)
            if why.startswith('memory guard'):
                # free the transducer tables (outputs are recomputed on demand); the search below only
                # needs a prefix that still runs, and an earlier failure point is safe (replayed exactly)
                s.Rs.memo = [dict() for _ in s.Rs.memo]
                import gc; gc.collect()
        if ok:
            # frontier: the head steps onto a new blank block left of everything
            s.J += 1
            s.top = s.nodej(s.J, nid2, (0,) * s.w)
            s.Rs.blocks = rbl
            s.t += lst + rst
            # head: first cell of the new block, state q.  Keep running inside the engine: the head is outside the
            # core, so materialise and simulate directly until it is back in the core.
            levels = s.levels_of(s.top)
            s.tape = s.materialise(levels, rbl)
            s.h = s.b - s.cl - 1 - (s.J - 1) * s.w; s.q = q
            s.events.append(s.t)
            return True
        # locate the failing right symbol: largest p whose prefix is processed cleanly
        # galloping search first (the failing symbol is usually near the start; testing huge prefixes is slow).
        # The search can take hours: its state (lo, hi, g, phase) is offered to on_search after every test and can
        # be handed back through search_hint, keyed by the configuration and the word's content hash.
        key = (s.t, s.b, s.h, s.q, R.len[rp], R.h1[rp], R.h2[rp])
        hint = s.search_hint if getattr(s, 'search_hint', None) and s.search_hint[0] == key else None
        cb = getattr(s, 'on_search', None)
        if hint:
            _, lo, hi, g, phase = hint; s.hint_used = getattr(s, 'hint_used', 0) + 1
        else:
            lo, hi, g, phase = 0, R.len[rp], 1, 0
        while phase == 0 and g < hi:
            try:
                s.Rs.run(rope_prefix(R, rp, g)); lo = g; g *= 2
            except Trouble:
                hi = g - 1; phase = 1
            if cb: cb((key, lo, hi, g, phase))
        phase = 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            try:
                s.Rs.run(rope_prefix(R, rp, mid)); lo = mid
            except Trouble:
                hi = mid - 1
            if cb: cb((key, lo, hi, g, phase))
        p = lo
        rbl, rst = s.Rs.run(rope_prefix(R, rp, p))
        try:
            s.event_run(budget=p)
            raise RuntimeError('replay did not stop')
        except Stop as e:
            levels = e.levels  # core, block1, ...
            lst = e.steps; q = e.q
        s.tape = s.materialise(levels, rbl)
        s.h = s.b + s.cr + 1; s.q = q; s.t += lst + rst
        s.excursions += 1
        if not s.dlearn(10**7, until_core=True, stack0=[(-1, q)]):
            return False
        # failures right at the start of the word, again and again, mean the right side still has much to learn:
        # simulate directly for longer (doubling while the streak lasts) instead of paying for a whole left
        # recomputation per learned answer
        if p < 64: s.early_streak = getattr(s, 'early_streak', 0) + 1
        else: s.early_streak = 0
        if s.early_streak >= 1:
            s.dlearn(min(20000 << min(s.early_streak, 12), 2 * 10**7))
        # the shuttle may have moved: look again
        cnt = Counter()
        s.dlearn(20000, count=cnt)
        b = s.choose(cnt)
        if b != s.b:
            s.build(b); s.rebuilds += 1
            s.dlearn(20000)
        if not s.back_to_core(): return False
        s.rebuild_keep()
        return None
    def dlearn(s, n, until_core=False, stack0=None, count=None):
        """plain simulation that records, for the core's right edge and every right block boundary, the state the
        head comes back in after leaving outwards (rho).  A changed response clears the right side's memo.
        With until_core, stops as soon as the head is back inside the core (returns False if that takes > n steps)."""
        T = s.T; tape = s.tape; h = s.h; q = s.q
        b = s.b; e0 = b + s.cr  # last core cell
        w = s.w; stack = list(stack0) if stack0 else []
        for _ in range(n):
            if until_core and h <= e0: break
            r = tape.get(h, 0); tr = T[q][r]
            if tr is None:
                s.h, s.q = h, q; s.halted = s.t + 1; raise Trouble('HALT')
            if tr[0]: tape[h] = 1
            elif r: del tape[h]
            h2 = h + tr[1]; q = tr[2]; s.t += 1; s.direct += 1
            if h2 > h and h >= e0 and (h - e0) % w == 0:
                stack.append(((h - e0) // w - 1, q))
            elif h2 < h and h2 >= e0 and (h2 - e0) % w == 0:
                k = (h2 - e0) // w - 1
                while stack and stack[-1][0] > k: stack.pop()
                if stack and stack[-1][0] == k:
                    k0, qo = stack.pop()
                    if k == -1: d = s.core_rho['R']
                    else:
                        s.Rs.ensure(k); d = s.Rs.rho[k]
                    old = d.get(qo)
                    if old != q:
                        if old is not None:
                            s.rho_changes += 1
                            if s.rho_changes < 40: s.log('rho change at t=%d boundary %d: %s->%s was %s' % (s.t, k, 'ABCDEF'[qo], 'ABCDEF'[q], 'ABCDEF'[old]))
                            s.Rs.memo = [dict() for _ in s.Rs.memo]
                            if k == -1: s.core_changes += 1
                        d[qo] = q
                        if k == -1: s._rv = None
            h = h2
            if count is not None: count[h] += 1
        s.h, s.q = h, q
        if until_core: return h <= e0
        return True
    def reset_right(s, why):
        """forget the right side's learned responses (they may come from a probe of stale contents); if the core's
        own right response was wrong, the left memo depends on it and is dropped too."""
        s.Rs.rho = [dict() for _ in s.Rs.rho]; s.Rs.memo = [dict() for _ in s.Rs.memo]
        if 'block 0:' in why:
            s.core_rho = {'R': {}, 'L': {}}; s.memo = {}; s.nodes = {}; s.ninfo = []; s.R = Ropes()
            s.b = None
    def back_to_core(s, cap=10**6):
        n = 0
        while not (s.b - s.cl <= s.h <= s.b + s.cr):
            s.dstep(1); n += 1
            if n > cap: return False
        return True
    def pick_pivot(s, n):
        cnt = Counter()
        s.dstep(n, cnt)
        return s.choose(cnt)
    def choose(s, cnt):
        best = None
        for p in cnt:
            v = sum(cnt.get(x, 0) for x in range(p - s.cl, p + s.cr + 1))
            if best is None or v > best[0]: best = (v, p)
        ob = getattr(s, 'b', None)
        if ob is not None and sum(cnt.get(x, 0) for x in range(ob - s.cl, ob + s.cr + 1)) >= 0.9 * best[0]:
            return ob
        return best[1]
    def run(s, tmax, report=None, every=5.0, plain=20000, start_engine=False):
        t0 = time.time(); nextrep = 0; engine = start_engine
        while s.t < tmax:
            try:
                if not engine:
                    if getattr(s, 'b', None) is not None: s.dlearn(plain)
                    else: s.dstep(plain)
                    b = s.pick_pivot(20000)
                    s.build(b); s.rebuilds += 1
                    s.dlearn(20000)
                    if not s.back_to_core(): continue
                    # rebuild the cut from the tape now
                    s.build(b)
                    engine = True
                ok = s.step_engine()
                if ok is None:
                    continue
                if ok:
                    # head is on the frontier; walk back into the core directly
                    if not s.back_to_core():
                        engine = False; continue
                    s.rebuild_keep()
                else:
                    engine = False
            except Trouble as e:
                if s.halted: return 'HALT'
                s.fails['engine: ' + str(e)[:60]] += 1
                if engine and 'core rho unknown' in str(e):
                    # learn the missing response by plain simulation and stay with the same cut
                    try:
                        s.dlearn(3000)
                        if s.back_to_core():
                            s.rebuild_keep(); continue
                    except Trouble:
                        if s.halted: return 'HALT'
                engine = False
                # the engine state is not committed: plain simulation from the current tape
            if report and time.time() - t0 >= nextrep:
                report(s); nextrep = time.time() - t0 + every
        return 'T'
    def rebuild_keep(s):
        """re-cut the current tape with the same pivot, keeping the memo tables (nodes are content-addressed)."""
        b = s.b; w = s.w
        lo = min(min(s.tape), s.h); hi = max(max(s.tape), s.h)
        core = tuple(s.tape.get(x, 0) for x in range(b - s.cl, b + s.cr + 1))
        nid = s.node0(core)
        x = b - s.cl - 1; j = 0
        while x >= lo:
            j += 1
            nid = s.nodej(j, nid, tuple(s.tape.get(x - i, 0) for i in range(w))); x -= w
        s.J = j; s.top = nid
        Rb = []; x = b + s.cr + 1
        while x <= hi:
            Rb.append(tuple(s.tape.get(x + i, 0) for i in range(w))); x += w
        s.Rs.blocks = Rb
        while len(s.Rs.rho) < len(Rb): s.Rs.rho.append(dict()); s.Rs.memo.append(dict())

def rle(tape, h, q):
    lo = min(min(tape), h); hi = max(max(tape), h)
    out = []; x = lo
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
    ap.add_argument('--mirror', action='store_true'); ap.add_argument('--events')
    a = ap.parse_args()
    m = mirror(a.machine) if a.mirror else a.machine
    e = Engine(m, a.cl, a.cr, a.w)
    t0 = time.time()
    def rep(s):
        print('t=%.4g exc=%d rhochg=%d events=%d rebuilds=%d direct=%d oracles=%d nodes=%d J=%d fails=%s %.1fs' %
              (s.t, s.excursions, s.rho_changes, len(s.events), s.rebuilds, s.direct, s.oracles, len(s.ninfo) if hasattr(s, 'ninfo') else 0,
               getattr(s, 'J', 0), dict(s.fails.most_common(4)), time.time() - t0), flush=True)
    res = e.run(int(a.tmax), rep, a.every)
    rep(e)
    print(res, e.halted)
