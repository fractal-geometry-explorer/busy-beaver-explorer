"""Translated cycles of the whole reduced tape ("N1" in notes/stack-reduction-recipe).

`rleaccel_rec.RecSim` proves cycle rules on a window of W runs on each side of the head, and only when the same
window shape comes back twice with the same macro gap (at most `maxloop` macro steps).  A machine whose orbit is a
translated cycle of the *whole* reduced tape -- the same sequence of block symbols, the same state and direction,
with run lengths moved by a fixed vector -- is not found that way when the tape has more than W runs on a side, or
when the cycle is long (DeepMind's PR 125 cycle is 25,928 macro steps; `1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB`
repeats `CapCR k -> CapCR (k+3)` after 38,379 reduced steps).

GlobSim runs RecSim (every local rule, jump and split as before) and, at sample points, keys the whole tape by its
block symbols (counts dropped).  When one key has been seen three times with the same macro gap and the same change
of every run length, it tries to prove one global cycle: RecSim.try_prove with the window set to the whole tape (the
replay uses plain macro steps and the earlier proved local rules, exactly as a local proof does).  If the proved rule
has no shrinking length (no counter fixes its number of cycles), it repeats forever: the machine never halts.

Sample points: 'edge' (default) -- the head faces the infinite blank end of the tape; 'turn' -- the head faces the
end or changed direction; 'all' -- every macro step.

Trust level: trusted computation (Python), on top of rleaccel_rec's symbolic replay.  `record=True` keeps the replay
for `rleaccel_lean` like any other rule.

usage: python3 tools/py/bbtools/globcycle.py MACHINE [K] [SECONDS] [--sample=edge|turn|all] [--maxblocks=N]
"""
import inspect
import os
import sys
import textwrap
import time

try:
    from .rleaccel_rec import RecSim, ProofFail, INF, NeedSplit  # noqa: F401
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from rleaccel_rec import RecSim, ProofFail, INF, NeedSplit  # noqa: F401
    import rleaccel_rec


def _make_global_try_prove():
    """RecSim.try_prove with the proof window = the whole tape (variables chosen over every run), while earlier
    rules are still matched on their W-run windows."""
    src = textwrap.dedent(inspect.getsource(RecSim.try_prove))
    old = "curL, curR = self.L[-self.W:], self.R[-self.W:]"
    assert src.count(old) == 1
    src = src.replace(old, "curL, curR = self.L, self.R")
    # stop at the p-th return of the shape, not the first (a cycle may pass its own shape p - 1 times on the way)
    import re
    pat = re.compile(r"(all\(a\[0\] == b\[0\] for a, b in zip\(R, oR\)\):\n)( +)break\n")
    assert len(pat.findall(src)) == 1
    src = pat.sub(lambda mo: mo.group(1) + mo.group(2) + "self._gmatch += 1\n" + mo.group(2)
                  + "if self._gmatch >= self._gperiod:\n" + mo.group(2) + "    break\n", src)
    # every variable's minimum is its value at the start of the cycle: a rule that never shrinks a length is then
    # applied to lengths at or above those values only, which is all a non-halting verdict needs, and inner rules
    # with larger minimums apply symbolically
    anchor = "q, d = oq, od\n"
    assert src.count(anchor) == 1
    ind = " " * 4
    src = src.replace(anchor, "for _v, (_side, _i) in enumerate(home):\n" + ind * 2 + "_c = (oL if _side == 0 else oR)[_i][1]\n"
                      + ind * 2 + "_md, _r = split.get(_v, (1, 0))\n" + ind * 2 + "mins[_v] = max(mins[_v], (_c - _r) // _md)\n"
                      + ind + anchor, 1)
    src = src.replace("def try_prove(", "def try_prove_global(", 1)
    mod = sys.modules[RecSim.__module__]
    ns = dict(mod.__dict__)
    exec(compile(src, "<globcycle:try_prove_global>", "exec"), ns)
    return ns["try_prove_global"]


class GlobSim(RecSim):
    def __init__(self, m, k=1, sample="edge", maxblocks=600, gmaxloop=2_000_000, hist_keep=16, **kw):
        kw.setdefault("max_level", 8)
        super().__init__(m, k, **kw)
        self.machine = m
        self.sample = sample
        self.maxblocks = maxblocks
        self.gmaxloop = gmaxloop
        self.ghist = {}           # key -> list of (nmacro, counts, snapshot or None)
        self.gtries = 0
        self.gfails = {}
        self.gproved = None       # the global rule, when one is proved
        self.gwhere = None        # (nmacro at start of the proved cycle, gap)
        self.nsamples = 0
        self.hist_keep = hist_keep
        self._gmatch = 0
        self._gperiod = 1
        self._lastd = self.d

    _try_prove_global = None

    def _is_sample(self):
        s = self.sample
        if s == "all":
            return True
        top = (self.R if self.d == 1 else self.L)[-1][1]
        if top == INF:
            return True
        if s == "turn" and self.d != self._lastd:
            return True
        return False

    def gcheck(self):
        L, R = self.L, self.R
        if len(L) + len(R) > self.maxblocks:
            return
        self.nsamples += 1
        key = (self.q, self.d, tuple(r[0] for r in L), tuple(r[0] for r in R))
        cnts = tuple(r[1] for r in L if r[1] != INF) + tuple(r[1] for r in R if r[1] != INF)
        h = self.ghist.get(key)
        snap = (self.q, self.d, [r[:] for r in L], [r[:] for r in R], self.nmacro, self.steps)
        if h is None:
            self.ghist[key] = [(self.nmacro, cnts, snap)]
            if len(self.ghist) > 200000:
                self.ghist.clear()
            return
        h.append((self.nmacro, cnts, snap))
        if len(h) > self.hist_keep:
            del h[0]
        rule = None
        for p in range(1, (len(h) - 1) // 2 + 1):
            (n1, c1, _), (n2, c2, s2), (n3, c3, _) = h[-1 - 2 * p], h[-1 - p], h[-1]
            d1 = [b - a for a, b in zip(c1, c2)]
            d2 = [b - a for a, b in zip(c2, c3)]
            if d1 != d2 or not any(d1):
                continue
            fk = (key, p)
            if self.gfails.get(fk, 0) >= 3:
                continue
            self.gtries += 1
            if GlobSim._try_prove_global is None:
                GlobSim._try_prove_global = _make_global_try_prove()
            ml = self.maxloop
            self.maxloop = self.gmaxloop
            gap = max(n3 - n2, n2 - n1)
            self._gperiod = p
            old = (s2[0], s2[1], s2[2], s2[3], s2[4], s2[5], gap)
            try:
                rule = self._prove_global(key, old, gap)
            except ProofFail as e:
                self.gfails[fk] = self.gfails.get(fk, 0) + 1
                self.glastfail = str(e)
                rule = None
                continue
            finally:
                self.maxloop = ml
            break
        if rule is None:
            return
        deltas, aff = rule[3], (rule[8] if len(rule) > 8 else None)
        cond = rule[7] if len(rule) > 7 else None
        if aff is not None:
            forever = not aff[6]
        else:
            forever = all(dl >= 0 for dl in deltas) and not (cond and any(md > 1 and dl % md for (md, _), dl in zip(cond, deltas)))
        if forever:
            self.gproved = rule
            self.gwhere = (n2, gap, p)
            self.gstart = h[-1 - p][2]          # the run's state where the proved cycle starts
            self.gend = h[-1][2]                # and p returns later
            self.nonhalt = "global translated cycle (%d macro steps from macro %d, deltas %s)" % (
                gap, n2, [d for d in deltas])
        else:
            self.gfails[fk] = self.gfails.get(fk, 0) + 1
            self.glastfail = "has a counter"

    def _prove_global(self, key, old, gap):
        split = {}
        while True:
            self._gmatch = 0
            try:
                return GlobSim._try_prove_global(self, key, old, gap, split)
            except NeedSplit as e:
                if self.record or e.mod > self.maxmod or len(split) >= 3 or split.get(e.v, (1, 0))[0] >= e.mod:
                    raise ProofFail("split")
                # the variable's home in the whole tape
                n = 0
                found = None
                for side, src, cur in ((0, old[2], self.L), (1, old[3], self.R)):
                    for i, (s, c) in enumerate(src):
                        if c != INF and (c != cur[i][1] or c >= self.gen_thresh):
                            if n == e.v:
                                found = cur[i][1]
                            n += 1
                if found is None:
                    raise ProofFail("no such variable")
                split[e.v] = (e.mod, found % e.mod)

    def grun(self, max_macro, deadline=None):
        while self.nmacro < max_macro and self.halted is None and self.nonhalt is None and self.overflow is None:
            if deadline is not None and (self.nmacro & 1023) == 0 and time.time() > deadline:
                break
            self.run(self.nmacro + 1)
            if self.halted is None and self.nonhalt is None and self._is_sample():
                self.gcheck()
            self._lastd = self.d


def verify_hit(s, maxmacro=10 ** 8):
    """independent check of one concrete period of a proved global cycle: plain macro steps (no rules) from the
    recorded start state must reach the recorded end state exactly (state, direction, every run)"""
    try:
        from .rleaccel import Sim
    except ImportError:
        from rleaccel import Sim
    q, d, L, R = s.gstart[:4]
    eq, ed, eL, eR = s.gend[:4]
    v = Sim(s.machine, s.k, prove=False, back=s.back)
    v.q, v.d, v.L, v.R = q, d, [r[:] for r in L], [r[:] for r in R]
    while v.nmacro < maxmacro:
        v.run(v.nmacro + 1)
        if v.halted is not None or v.nonhalt is not None:
            return False
        if v.q == eq and v.d == ed and v.L == eL and v.R == eR:
            return v.steps == s.gend[5] - s.gstart[5]
    return None


def main(argv):
    import math
    sys.set_int_max_str_digits(0)
    opts = {a.split("=", 1)[0][2:]: a.split("=", 1)[1] for a in argv if a.startswith("--") and "=" in a}
    args = [a for a in argv if not a.startswith("--")]
    m = args[0]
    ka = args[1] if len(args) > 1 else "1"
    secs = float(args[2]) if len(args) > 2 else 60
    k, _, w = ka.partition("b")
    back = (int(w) if w else 1) if _ else 0
    s = GlobSim(m, int(k), back=back, sample=opts.get("sample", "edge"), maxblocks=int(opts.get("maxblocks", 600)))
    t0 = time.time()
    s.grun(10 ** 18, deadline=t0 + secs)
    v = "HALT" if s.halted else (s.nonhalt or s.overflow or "open")
    print("%s K=%s macro=%d log10steps=%.2f samples=%d keys=%d gtries=%d %.0fs %s" % (
        m, ka, s.nmacro, math.log10(max(s.steps, 1)), s.nsamples, len(s.ghist), s.gtries, time.time() - t0, v),
        flush=True)
    return s


if __name__ == "__main__":
    main(sys.argv[1:])
