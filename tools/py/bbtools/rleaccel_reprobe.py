"""Re-probe the block size when an rleaccel_rec run stalls.

`rleaccel_rec.probe` picks the block size K and the back-symbol setting once, from a short run from the blank tape.
Many machines change their tape structure later: the K that was best early stops making progress (no proved rule
applies any more, so the run falls back to plain macro steps).  Here a run is watched; when its log10(steps) grows
too slowly over a time window (see `adaptive`), the current tape is converted to every other (K, back) setting that can
represent it compactly, each candidate (and the current run) gets a short equal time budget, and the run continues
with whichever got furthest.

Converting a tape.  `Sim.stacks()` gives the tape (back block put back) as runs of k-cell blocks.  Each run of a
block repeated c times is a periodic cell string; with the minimal period p of the block's cells, it regroups into a
single run of k'-cell blocks exactly when p divides k' (apart from a few cells at each end, which become separate
blocks).  A run with p not dividing k' would break up into alternating blocks, so the conversion is refused when such
a run is long (see `MAX_BREAK`).  For the back-symbol machine the first k' cells behind the head become the back
block.  Step counts are not touched: a conversion does not move the machine, it only redraws the tape.

Every conversion is checked by `same_tape`, which compares the two tapes cell for cell without expanding them
(Fine and Wilf: two periodic strings with periods p, q that agree on their first p + q cells agree everywhere), and
the head state and direction; a mismatch raises.  `tools/tests/test_rleaccel_reprobe.py` also compares converted runs
with direct simulation.

Trust level: trusted computation (Python), as for rleaccel_rec.

usage: python3 tools/py/bbtools/rleaccel_reprobe.py MACHINE [SECONDS] [--window W] [--probe P]
       python3 tools/py/bbtools/rleaccel_reprobe.py MACHINE --replay 'K@0,K2b@NMACRO,...' [--macro N]
           (rerun a schedule printed by a run: start at K, switch at the given macro step counts)
"""
import math
import os
import sys
import time

try:
    from .rleaccel import INF
    from .rleaccel_rec import RecSim, probe, label
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from rleaccel import INF  # noqa: E402
    from rleaccel_rec import RecSim, probe, label  # noqa: E402

MAX_BREAK = 2000      # most blocks a long run may break into when its period does not divide the new block size
KS = (1, 2, 3, 4, 5, 6, 8, 10, 12)


class NotConvertible(Exception):
    pass


def bits(v, k):
    return tuple((v >> (k - 1 - i)) & 1 for i in range(k))


def side_runs(s):
    """the tape on each side of the head, nearest cell first, as lists of (cells, count); cells is a tuple of cells
    in outward order (right to left on the left side).  The infinite zero run is left out."""
    L, R = s.stacks()
    k = s.k
    cells = getattr(s.mm, "cells", None) or (lambda v: bits(v, k))    # a motif tape has words of any width
    left = [(cells(v)[::-1], c) for v, c in reversed(L[1:])]
    right = [(cells(v), c) for v, c in reversed(R[1:])]
    for v, c in (L[0], R[0]):
        assert v == 0 and c == INF, (v, c)
    return left, right


def min_period(pat):
    n = len(pat)
    for p in range(1, n + 1):
        if n % p == 0 and pat[p:] == pat[:-p]:
            return pat[:p]
    return pat


class Stream:
    """cells of a list of (cells, count) runs, followed by zeros forever"""

    def __init__(self, runs):
        self.runs = [(min_period(p), c * len(p) // len(min_period(p))) for p, c in runs if c]
        self.i = 0          # current run
        self.off = 0        # cells used of it

    def left_in_run(self):
        if self.i >= len(self.runs):
            return None     # zeros forever
        p, c = self.runs[self.i]
        return len(p) * c - self.off

    def take(self, n):
        out = []
        while n:
            r = self.left_in_run()
            if r is None:
                out.extend([0] * n)
                return out
            p, _ = self.runs[self.i]
            t = min(n, r)
            out.extend(p[(self.off + j) % len(p)] for j in range(t))
            self.advance(t)
            n -= t
        return out

    def advance(self, t):
        self.off += t
        p, c = self.runs[self.i]
        if self.off == len(p) * c:
            self.i += 1
            self.off = 0


def regroup(runs, k2, skip=0):
    """the cells of `runs` (after the first `skip`) as runs of k2-cell blocks, nearest first: [(cells, count)],
    trailing zero blocks dropped"""
    st = Stream(runs)
    st.take(skip)
    out = []

    def emit(blk, n):
        blk = tuple(blk)
        if out and out[-1][0] == blk:
            out[-1][1] += n
        else:
            out.append([blk, n])

    while True:
        r = st.left_in_run()
        if r is None:
            break
        p, _ = st.runs[st.i]
        n = len(p)
        if r >= 2 * k2 + n and k2 % n == 0:
            # inside a long periodic run: the blocks are all the same until the run ends
            nb = r // k2
            ph = st.off % n
            blk = (p[ph:] + p[:ph]) * (k2 // n)
            emit(blk, nb)
            st.advance(nb * k2)
            continue
        if r > MAX_BREAK * k2:
            raise NotConvertible("run of period %d breaks into %d blocks of %d" % (n, r // k2, k2))
        emit(st.take(k2), 1)
    while out and not any(out[-1][0]):
        out.pop()
    return [(b, c) for b, c in out]


def same_runs(a, b):
    """do two lists of (cells, count) runs (each followed by zeros forever) spell the same cell string?"""
    sa, sb = Stream(a), Stream(b)
    while True:
        ra, rb = sa.left_in_run(), sb.left_in_run()
        if ra is None and rb is None:
            return True
        pa = sa.runs[sa.i][0] if ra is not None else (0,)
        pb = sb.runs[sb.i][0] if rb is not None else (0,)
        oa, ob = (sa.off if ra is not None else 0), (sb.off if rb is not None else 0)
        n = min(x for x in (ra, rb) if x is not None)
        # Fine and Wilf: equal on len(pa) + len(pb) cells => equal on all n cells
        for j in range(min(n, len(pa) + len(pb))):
            if pa[(oa + j) % len(pa)] != pb[(ob + j) % len(pb)]:
                return False
        if ra is not None:
            sa.advance(n)
        if rb is not None:
            sb.advance(n)


def same_tape(s, t):
    if s.state() != t.state() or s.d != t.d or s.steps != t.steps:
        return False
    (la, ra), (lb, rb) = side_runs(s), side_runs(t)
    return same_runs(la, lb) and same_runs(ra, rb)


def convert(s, k2, back2, m, make=None):
    """a new RecSim at block size k2 on the tape, state and step count of s.  back2: False/0 for plain k2-blocks,
    True/1 for the back-symbol machine, w >= 2 to carry w blocks behind the head.  make(): an empty simulator of that
    block size and back width to fill in (default RecSim(m, k2, back=back2)), e.g. one with other options or a motif
    tape.  Rules are not carried over (they are about k-blocks).  Raises NotConvertible."""
    left, right = side_runs(s)
    d = s.d
    q = s.state()
    w = int(back2)
    t = make() if make else RecSim(m, k2, back=w)
    assert t.k == k2 and t.back == w, (t.k, t.back, k2, w)
    skip = (0, 0)
    b = 0
    if w:
        behind = left if d == 1 else right
        bc = Stream(behind).take(w * k2)        # outward from the head: b_1 first
        for i in range(w):
            blk = bc[i * k2:(i + 1) * k2]
            if d == 1:
                blk = blk[::-1]         # outward order is right to left; a block's value reads left to right
            v = 0
            for c in blk:
                v = 2 * v + c
            b |= v << (i * k2)
        skip = (w * k2, 0) if d == 1 else (0, w * k2)
    nl = regroup(left, k2, skip[0])
    nr = regroup(right, k2, skip[1])

    def val(cells):
        v = 0
        for c in cells:
            v = 2 * v + c
        return v
    t.L = [[0, INF]] + [[val(blk[::-1]), c] for blk, c in reversed(nl)]
    t.R = [[0, INF]] + [[val(blk), c] for blk, c in reversed(nr)]
    t.q = (q << (w * k2)) | b if w else q
    t.d = d
    t.steps = s.steps
    t.nmacro = s.nmacro
    t.halted = s.halted
    t.nonhalt = s.nonhalt
    if not same_tape(s, t):
        raise AssertionError("conversion changed the tape: %s -> %s" % (label(s), label(t)))
    return t


def candidates(s, m, ks=KS):
    out = []
    for k2 in ks:
        for b2 in (False, True):
            if (k2, b2) == (s.k, s.back):
                continue
            try:
                out.append(convert(s, k2, b2, m))
            except NotConvertible:
                pass
    return out


def race(sims, budget, chunk=5000):
    """run each sim for budget/len(sims) seconds (round robin); furthest first, a finished run first"""
    used = [0.0] * len(sims)
    each = budget / max(1, len(sims))
    while True:
        live = [i for i, s in enumerate(sims) if used[i] < each and s.halted is None and s.nonhalt is None]
        if not live or any(s.halted is not None or s.nonhalt is not None for s in sims):
            break
        for i in live:
            t = time.time()
            sims[i].run(sims[i].nmacro + chunk)
            used[i] += time.time() - t
    return sorted(sims, key=lambda x: (x.halted is None and x.nonhalt is None, -x.steps))


def lg(s):
    return math.log10(max(s.steps, 1))


def adaptive(m, budget, window=None, probe_budget=None, first_probe=None, ks=KS, log=None):
    """run m for `budget` seconds.  The run is checked every `window` seconds: it has stalled if log10(steps) grew
    by less than 0.5 in the window, or by less than a quarter of the best window gain since the last switch.  Then
    the current run races all conversions for probe_budget seconds and the furthest goes on.  A race that keeps the
    current run doubles the window (so a run that is just slow is not raced over and over); a switch resets it.
    Returns (sim, schedule); the schedule is a list of (nmacro, label) switch points, for `replay`."""
    t0 = time.time()
    base = window or max(5.0, budget / 10)
    probe_budget = probe_budget or base / 4
    ranked = probe(m, first_probe or budget / 8)
    s = ranked[0]
    schedule = [(0, label(s))]
    if log:
        log("start %s at 10^%.2f" % (label(s), lg(s)))
    window = base
    best_gain = 0.0
    mark_t, mark_lg = time.time(), lg(s)
    while s.halted is None and s.nonhalt is None and time.time() - t0 < budget:
        s.run(s.nmacro + 20000)
        if time.time() - mark_t < window:
            continue
        g = lg(s) - mark_lg
        rate = g / (time.time() - mark_t) * base
        stalled = rate < 0.5 or rate < 0.25 * best_gain
        best_gain = max(best_gain, rate)
        left = budget - (time.time() - t0)
        if stalled and left > probe_budget:
            at = s.nmacro
            before = lg(s)
            pool = [s] + candidates(s, m, ks)
            best = race(pool, probe_budget)[0]
            if best is not s:
                schedule.append((at, label(best)))     # the candidates were converted at macro step `at`
                if log:
                    log("stall at 10^%.2f (gain %.2f per window): switch to %s, now 10^%.2f" % (
                        before, rate, label(best), lg(best)))
                s = best
                window = base
                best_gain = 0.0
            else:
                window *= 2
                if log:
                    log("stall at 10^%.2f (gain %.2f per window): keep %s" % (before, rate, label(s)))
        mark_t, mark_lg = time.time(), lg(s)
    return s, schedule


def parse_label(x):
    """'2' -> (2, 0), '2b' -> (2, 1), '2b3' -> (2, 3)"""
    k, b, w = x.partition("b")
    return int(k), (int(w) if w else 1) if b else 0


def replay(m, sched, macro):
    """rerun a schedule [(nmacro, label)] to `macro` macro steps (rules are re-proved after each switch, as in the
    original run, so the result is the same run)"""
    k, b = parse_label(sched[0][1])
    s = RecSim(m, k, back=b)
    for at, lab in sched[1:]:
        s.run(at)
        if s.halted is not None or s.nonhalt is not None:
            return s
        k, b = parse_label(lab)
        s = convert(s, k, b, m)
    s.run(macro)
    return s


def main(argv):
    sys.set_int_max_str_digits(0)
    m = argv[0]
    opts = {}
    pos = []
    i = 1
    while i < len(argv):
        if argv[i].startswith("--"):
            opts[argv[i][2:]] = argv[i + 1]
            i += 2
        else:
            pos.append(argv[i])
            i += 1
    t0 = time.time()
    if "replay" in opts:
        sched = []
        for part in opts["replay"].split(","):
            lab, at = part.split("@")
            sched.append((int(at), lab))
        s = replay(m, sched, int(float(opts.get("macro", sched[-1][0] + 10 ** 6))))
        sch = sched
    else:
        budget = float(pos[0]) if pos else 120
        s, sch = adaptive(m, budget, window=float(opts["window"]) if "window" in opts else None,
                          probe_budget=float(opts["probe"]) if "probe" in opts else None,
                          log=lambda x: print("  %.0fs %s" % (time.time() - t0, x), flush=True))
    print("K", label(s), "macro", s.nmacro, "log10steps %.3f" % lg(s), "steps_digits", len(str(s.steps)),
          "%.0fs" % (time.time() - t0), "HALT" if s.halted else (s.nonhalt or "open"))
    print("schedule", ",".join("%s@%d" % (lab, at) for at, lab in sch))
    return s


if __name__ == "__main__":
    main(sys.argv[1:])
