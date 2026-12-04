"""recsig: the record-alternation signature of tools/c/recseq.c (eqv screen), from an accelerated run
(tools/py/bbtools/rleaccel_rec.RecSim, block size K, plain or one back block).

Exactness: the blank tape beyond the visited part is a distinct symbol V (read as a 0 block), and the outermost
visited block on a side, while the head has not yet reached all K of its cells, carries a tag (its own symbol).  Only
plain macro steps may read V or a tagged block (a rule proof that would read one fails), so every new record cell is
made by a plain macro step, where the depth reached into the block is computed cell by cell.  So the record extents
are exact at any K.  (With the back block, the K cells left of the origin are carried from the start: records among
them, before the first left pull, are not seen.)

usage: python3 recsig.py MACHINE KSPEC SECONDS MAXEV      KSPEC: 1, 2, ..., 1b, 2b, ... (back width <= 1)
prints: MACHINE side:lo:hi:S ... | log10steps=.. halted=.. nonhalt=.. nev=.. K=..
"""
import sys, time, math
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'bbtools'))
from rleaccel import ProofFail, INF
from rleaccel_rec import RecSim, parse_k


class VMacro:
    def __init__(self, mm, k):
        self.mm, self.V, self.TAG, self.proving = mm, 1 << k, 1 << (k + 1), False
    def __getattr__(self, a):
        return getattr(self.mm, a)
    def trans(self, q, sym, d):
        if sym >= self.V:
            if self.proving:
                raise ProofFail('reads the edge')
            sym = 0 if sym == self.V else sym - self.TAG
        return self.mm.trans(q, sym, d)


class RecSig(RecSim):
    def __init__(self, m, k=1, back=0, maxev=2000, **kw):
        assert back in (0, 1)
        super().__init__(m, k, back=back, **kw)
        self.mm = VMacro(self.mm, k)
        self.V, self.TAG = self.mm.V, self.mm.TAG
        self.L = [[self.V, INF]]
        self.R = [[self.V, INF]]
        self.blocks = [1 if back else 0, 0]     # visited blocks per side (L, R); R's first block holds the origin
        self.reach = [k, k]                      # cells reached in the outermost visited block of each side
        self.last = -1
        self.ev = []
        self.maxev = maxev
        self._rm = {}

    def extent(self, side):
        n = self.blocks[side] * self.k - (self.k - self.reach[side])
        return n if side == 0 else n - 1

    def try_prove(self, *a, **kw):
        self.mm.proving = True
        try:
            return super().try_prove(*a, **kw)
        finally:
            self.mm.proving = False

    def depth(self, qc, sym, d):
        """how many cells of the block ahead the head reaches (entering it moving d) before leaving the window"""
        key = (qc, sym, d)
        r = self._rm.get(key)
        if r is not None:
            return r
        k, T = self.k, self.mm.T
        if self.back:
            q = qc >> k
            b = qc & ((1 << k) - 1)
            blocks, pos, a0 = ([b, sym], k, k) if d == 1 else ([sym, b], k - 1, 0)
            n = 2 * k
        else:
            q, blocks, pos, a0, n = qc, [sym], (0 if d == 1 else k - 1), 0, k
        cells = [(x >> (k - 1 - i)) & 1 for x in blocks for i in range(k)]
        best = 0
        for _ in range(100000):
            if a0 <= pos < a0 + k:
                best = max(best, pos - a0 + 1 if d == 1 else a0 + k - pos)
            t = T[(q, cells[pos])]
            if t is None:
                break
            cells[pos] = t[0]; pos += t[1]; q = t[2]
            if pos < 0 or pos >= n:
                break
        self._rm[key] = best
        return best

    def newrec(self, side, new_extent, q0):
        old = self.extent(side)
        if new_extent <= old:
            return
        if side != self.last and not (side == 1 and old < 0):
            lo = old + 1 if side == 0 else self.extent(0)
            hi = old + 1 if side == 1 else self.extent(1)
            if lo + hi > 0:
                self.ev.append((side, lo, hi, 'ABCDEFGH'[q0], self.steps))
        if not (side == 1 and old < 0):
            self.last = side

    def basic(self):
        d = self.d
        stack, other = (self.R, self.L) if d == 1 else (self.L, self.R)
        top = stack[-1]
        X = top[0]
        if X < self.V:
            return super().basic()
        side = 1 if d == 1 else 0
        real = 0 if X == self.V else X - self.TAG
        tr = self.mm.mm.trans(self.q, real, d)
        q0 = self.state()
        if tr[0] != 'ok':
            if tr[0] == 'halt':
                self.steps += tr[1]
                self.halted = tr
            else:
                self.nonhalt = 'in-block loop'
            return
        _, ns, nq, nd, st = tr
        dep = self.depth(self.q, real, d)
        if X == self.V:
            b, r = self.blocks[side] + 1, dep
        else:
            b, r = self.blocks[side], max(self.reach[side], dep)
        k = self.k
        newext = b * k - (k - r) - (1 if side == 1 else 0)
        self.newrec(side, newext, q0)
        self.blocks[side], self.reach[side] = b, r
        if X == self.V and nq == self.q and nd == d:
            self.nonhalt = 'runs off to infinity'
            return
        if X != self.V:
            stack.pop()
        if nd == d:
            tgt, sym = other, ns
        else:
            tgt, sym = stack, (ns if r >= k else self.TAG + ns)
        o = tgt[-1]
        if o[0] == sym and o[1] != INF and sym < self.V:
            o[1] += 1
        else:
            tgt.append([sym, 1])
        self.q, self.d = nq, nd
        self.steps += st


def run(m, kspec, seconds, maxev, maxsteps=None):
    k, w = parse_k(kspec)
    s = RecSig(m, k, back=w, maxev=maxev)
    t0 = time.time()
    while (s.halted is None and s.nonhalt is None and s.overflow is None and time.time() - t0 < seconds
           and len(s.ev) < maxev and (maxsteps is None or s.steps < maxsteps)):
        s.run(s.nmacro + 2000, stop=maxsteps)
    return s


def fmt(m, s, kspec):
    ev = ' '.join('%d:%d:%d:%s' % e[:4] for e in s.ev)
    return '%s %s | log10steps=%.2f halted=%d nonhalt=%s nev=%d K=%s' % (
        m, ev, math.log10(max(s.steps, 1)), s.halted is not None,
        (s.nonhalt or s.overflow or '').replace(' ', '_'), len(s.ev), kspec)


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    m, ks, sec, mx = sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4])
    print(fmt(m, run(m, ks, sec, mx), ks))
