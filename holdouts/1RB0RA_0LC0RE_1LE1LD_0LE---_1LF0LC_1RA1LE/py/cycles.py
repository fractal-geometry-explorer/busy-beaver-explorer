"""Cycle memo on top of the clock run of clock.py: doubling over the cycles between two ticks of one size.

The accelerated run of clock.py (`Hybrid`) is a deterministic process on the tape: cell-by-cell steps, and at
`0^g J(L, W)` the tick done at once.  Some runs settle into a pattern in which one tick size (k = KA) starts a
*cycle*: the run from one such tick to the next reads only a window of the tape around it, and the content of
that window left of the clock is a counter that each cycle increments.  Then 2^j cycles also read a window only,
and the memo below (like `Clock.Q` for P^(2^k)) does 2^j cycles at once:

  C(j, X)   2^j cycles from the configuration X at an anchor (state Y, head on the cell of a tick with k = KA),
            memoized on the window [p-d, p+e] of cells that the 2^j cycles read (the head position p relative).

A cycle is the run of `Hybrid` from an anchor, starting with that tick, up to the next tick with k = KA (not
done).  The cells read are tracked exactly: the cell under the head at each step; at each tick tried, the cells
it checks (the g cells left of the head, the block, and the cells of W read by Q, or by the abnormal Q).  Ticks
write only cells they read, so the window read is enough to apply the result.  A cycle fails (and is not used)
when the head comes within one cell of the left end of the tape (where the run reports its visits), when the
machine halts, or after more than MAXEV events; the run then goes on with `Hybrid` alone.  So the results are
those of `Hybrid`, which are those of the machine (clock.py, `tmcheck`).

usage: python3 cycles.py MACHINE KA LOG10STEPS [check STEPS]
  run: prints the visits of the left end like clock.py run, plus the leaps
  check: compares with Hybrid alone up to STEPS: the visits (time, block, word) and the configuration
         after every leap
"""
import sys, time
from clock import Clock, Hybrid, D, sci

MAXEV = 1 << 20


class Cycles:
    """The cycle memo for one Clock (shared by the outer run and by the P-steps)."""

    def __init__(self, c, KA):
        self.c = c
        self.KA = KA
        self.memo = {}          # j -> {(d, e): {bytes: (newbytes, delta, cost)}}

    def tick_try(self, tp, p, hi):
        """The tick at p, without changing tp: (kind, rmin, rmax, data) with kind None (no tick here) or 'tick'
        and data = (k, pre, r, cost, L, w0); [rmin, rmax] covers the cells read to decide."""
        c = self.c
        g, h = c.g, c.h
        rmin = rmax = p
        if tp[p] != h:
            return None, rmin, rmax, None
        rmin = p - g
        if any(tp[p - 1 - i] for i in range(g)):
            return None, rmin, rmax, None
        q = p + 1 - h
        L = 0
        while tp[q + L] == 1:
            L += 1
        rmax = max(rmax, q + L)
        if L < c.B0 or (L - c.B0) % g:
            return None, rmin, rmax, None
        k = (L - c.B0) // g
        w0 = q + L + 1
        W = bytes(tp[w0:hi + 1]).rstrip(b"\0")
        res = c.Q(k, W)
        if res[0] == "abn":
            rmax = max(rmax, w0 + res[1])
            return None, rmin, rmax, None
        pre, r, cost = res
        rmax = max(rmax, w0 + r - 1)
        return "tick", rmin, rmax, (k, pre, r, cost, L, w0)

    def apply_tick(self, tp, p, data):
        k, pre, r, cost, L, w0 = data
        g = self.c.g
        tp[p - g:w0 - 1] = self.c.jcells(L + g)[:-1]
        tp[w0:w0 + r] = pre
        return p - g, cost + D(k, g)

    def cycle(self, tp, p, lo, hi):
        """One cycle in place from the anchor at p, with the head kept at positions > lo + 1 (ticks are tried
        exactly there, as in Hybrid; P uses lo = G + g - 1).  Returns (p', cost, rmin, rmax, hi') or None."""
        c = self.c
        n = len(tp)
        kind, rmin, rmax, data = self.tick_try(tp, p, hi)
        if kind is None or data[0] != self.KA or rmax >= n - 64:
            return None
        p, cost = self.apply_tick(tp, p, data)
        hi = max(hi, rmax)
        st = c.Y
        Wt, Dm, St, Ht = c.W, c.Dm, c.S, c.H
        for _ in range(MAXEV):
            if p - 1 <= lo or p >= n - 65:
                return None
            if st == c.Y:
                kind, a, b, data = self.tick_try(tp, p, hi)
                rmin = min(rmin, a)
                rmax = max(rmax, b)
                if kind is not None:
                    if data[0] == self.KA:
                        return p, cost, rmin, rmax, hi
                    if b >= n - 64:
                        return None
                    p, c2 = self.apply_tick(tp, p, data)
                    cost += c2
                    hi = max(hi, b)
                    continue
            if p < rmin:
                rmin = p
            if p > rmax:
                rmax = p
            i = 2 * st + tp[p]
            if Ht[i]:
                return None
            tp[p] = Wt[i]
            p += Dm[i]
            st = St[i]
            cost += 1
            if p > hi:
                hi = p
        return None

    def get(self, j, tp, p, lo, hi):
        """2^j cycles in place.  Returns (p', cost, rmin, rmax, hi') or None (tp then undefined)."""
        mj = self.memo.get(j)
        if mj:
            for (d, e), tab in mj.items():
                if p - d - 1 <= lo or p + e >= len(tp) - 64:
                    continue
                r = tab.get(bytes(tp[p - d:p + e + 1]))
                if r is not None:
                    nb, delta, cost = r
                    tp[p - d:p + e + 1] = nb
                    return p + delta, cost, p - d, p + e, max(hi, p + e)
        before = bytes(tp)
        if j == 0:
            res = self.cycle(tp, p, lo, hi)
        else:
            a = self.get(j - 1, tp, p, lo, hi)
            if a is None:
                return None
            b = self.get(j - 1, tp, a[0], lo, a[4])
            if b is None:
                return None
            res = (b[0], a[1] + b[1], min(a[2], b[2]), max(a[3], b[3]), b[4])
        if res is None:
            return None
        np_, cost, rmin, rmax, hi2 = res
        d, e = p - rmin, rmax - p
        self.memo.setdefault(j, {}).setdefault((d, e), {})[before[rmin:rmax + 1]] = (bytes(tp[rmin:rmax + 1]),
                                                                                    np_ - p, cost)
        return res

    def is_anchor(self, tp, p, lo, hi):
        if p - 1 <= lo:
            return False
        kind, _, _, data = self.tick_try(tp, p, hi)
        return kind is not None and data[0] == self.KA

    def leap(self, tp, p, lo, hi, budget=None):
        """At an anchor: as many cycles at once as the memo allows (cost at most budget).  Returns
        (tp', p', cost, hi', leaps, rmax) with cost 0 when no leap was made (rmax: the last cell read)."""
        j, total, leaps, rm = 0, 0, 0, p
        while j >= 0:
            t2 = bytearray(tp)
            res = self.get(j, t2, p, lo, hi)
            if res is not None and (budget is None or total + res[1] <= budget):
                tp, (p, cost, _, r1, hi) = t2, res
                rm = max(rm, r1)
                total += cost
                leaps += 1
                j += 1
            else:
                j -= 1
        return tp, p, total, hi, leaps, rm


class CClock(Clock):
    """Clock whose P-steps leap over cycles of nested ticks too (lo = G + g - 1: ticks at pos - g > G)."""
    cyc = None

    def P(self, W):
        if self.cyc is None:
            return Clock.P(self, W)
        B0, g, h = self.B0, self.g, self.h
        G = 8
        off = G + len(self.plc) + len(self.prc)
        tp = bytearray(G) + self.plc + self.prc + bytearray(W) + bytearray(128)
        pos, st, t = G + len(self.plc), self.Z, self.base
        Wt, Dm, St, Ht = self.W, self.Dm, self.S, self.H
        hi = pos
        Y = self.Y
        j0 = self.jcells(B0)
        wend = off + len(W) - 1
        lo = G + g - 1
        cyc = self.cyc
        self.pcalls += 1
        while True:
            if st == Y and pos - g > G and tp[pos] == h and self.zeros_left(tp, pos):
                if len(tp) - max(hi, wend) < 256:
                    tp += bytearray(len(tp))
                if cyc.is_anchor(tp, pos, lo, max(hi, wend)):
                    tp2, p2, cost, _, _, rm = cyc.leap(tp, pos, lo, max(hi, wend))
                    if cost:
                        tp, pos, t, hi = tp2, p2, t + cost, max(hi, rm)
                        continue
                mres = self.macro_at(tp, pos, hi, wend)
                if mres is not None:
                    tp, pos, hi, c = mres
                    t += c
                    continue
            i = 2 * st + tp[pos]
            if Ht[i]:
                return ("abn", max(0, hi - off + 1))
            tp[pos] = Wt[i]
            pos += Dm[i]
            st = St[i]
            t += 1
            if pos > hi:
                hi = pos
                if hi >= len(tp) - 2:
                    tp += bytearray(len(tp))
            if pos <= G:
                if pos < G:
                    return ("abn", max(0, hi - off + 1))
                if st == Y and tp[G] == h:
                    ok = tp[G:G + len(j0)] == j0
                    if not ok:
                        return ("abn", max(0, hi - off + 1))
                    r = max(0, hi - off + 1)
                    return (bytes(tp[off:off + r]), r, t)


class CycleRun(Hybrid):
    def __init__(self, m, KA, size=1 << 12, inner=True):
        super().__init__(m, size)
        c = CClock(m)
        c.banded, c.nested = self.c.banded, self.c.nested
        self.c = c
        self.cyc = Cycles(c, KA)
        if inner:
            c.cyc = self.cyc
        self.leaps = 0

    @property
    def memo(self):
        return self.cyc.memo

    def leap(self, limit):
        if self.hi + 256 >= len(self.tp) or self.lo < 4:
            self.grow()
        tp, p, cost, hi, n, _ = self.cyc.leap(self.tp, self.pos, self.lo, self.hi, limit - self.t)
        if not cost:
            return False
        self.tp, self.pos, self.hi = tp, p, hi
        self.t += cost
        self.leaps += n
        return True

    def visits(self, limit):
        X = self.c.X
        while self.t < limit:
            if self.st == X and self.pos == self.lo and not any(self.tp[self.pos:self.pos + 1 + self.v]):
                L, W = self.tape()
                yield self.t, L, W
            if (self.pos - 1 > self.lo and self.st == self.c.Y
                    and self.cyc.is_anchor(self.tp, self.pos, self.lo, self.hi) and self.leap(limit)):
                continue
            if self.pos - 1 > self.lo and self.try_macro():
                continue
            if not self.step():
                yield "HALT", self.t, None
                return


def run(m, KA, log10, out=sys.stdout):
    h = CycleRun(m, KA)
    t0 = time.time()
    lastL = None
    for t, L, W in h.visits(10 ** int(log10) if log10 >= 100 else int(10 ** log10)):
        if t == "HALT":
            print("HALT", L, file=out, flush=True)
            return
        if lastL is None or L != lastL + h.c.g:
            print(f"{time.time() - t0:7.0f}s visit {sci(t)} L={L} |W|={len(W)} leaps={h.leaps}"
                  f" memo={sum(len(x) for v in h.memo.values() for x in v.values())}", file=out, flush=True)
        lastL = L
    print(f"{time.time() - t0:7.0f}s reached {sci(h.t)} (no halt) leaps={h.leaps}", file=out, flush=True)


def check(m, KA, steps):
    """Compare with Hybrid alone up to `steps`: every visit (time, block, word), and the whole configuration
    after every leap (Hybrid reaches the same time at the same anchor)."""
    c = CycleRun(m, KA)
    snaps = {}
    leap = c.leap

    def lp(limit):
        ok = leap(limit)
        if ok:
            snaps[c.t] = (c.pos - c.lo, c.st, bytes(c.tp[c.lo:c.hi + 1]).rstrip(b"\0"))
        return ok
    c.leap = lp
    va = list(c.visits(steps))
    h = Hybrid(m)
    seen = [0, 0]
    tm = h.try_macro

    def tm2():
        v = snaps.get(h.t)
        if v is not None:
            seen[0 if v == (h.pos - h.lo, h.st, bytes(h.tp[h.lo:h.hi + 1]).rstrip(b"\0")) else 1] += 1
        return tm()
    h.try_macro = tm2
    vb = list(h.visits(steps))
    if va != vb:
        n = next((i for i, (x, y) in enumerate(zip(va, vb)) if x != y), min(len(va), len(vb)))
        return f"MISMATCH at visit {n}"
    if seen[1] or seen[0] != len(snaps):
        return f"MISMATCH: {seen[0]} of {len(snaps)} leap ends agree, {seen[1]} differ"
    return f"ok: {len(va)} visits and all {len(snaps)} leap ends agree"


if __name__ == "__main__":
    m, KA = sys.argv[1], int(sys.argv[2])
    if len(sys.argv) > 3 and sys.argv[3] == "check":
        print(check(m, KA, int(float(sys.argv[4]))))
    else:
        run(m, KA, float(sys.argv[3]))
