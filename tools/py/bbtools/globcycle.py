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
    # optional trace hook (debugging): self._ghook(q, d, L, R, steps, split) before every step of the replay
    pat2 = re.compile(r"\n( +)n \+= 1\n")
    assert len(pat2.findall(src)) == 1
    src = pat2.sub(lambda mo: "\n" + mo.group(1) + "n += 1\n" + mo.group(1)
                   + "if self._ghook is not None:\n" + mo.group(1) + "    self._ghook(q, d, L, R, steps, split)\n", src)
    src = src.replace("def try_prove(", "def try_prove_global(", 1)
    mod = sys.modules[RecSim.__module__]
    ns = dict(mod.__dict__)
    exec(compile(src, "<globcycle:try_prove_global>", "exec"), ns)
    return ns["try_prove_global"]


def _make_param_try_prove():
    """RecSim.try_prove for a one-parameter family: every run length that moved by a_v > 0 between returns is
    written c_v + a_v * n (c_v its value at the cycle start, n >= 0 one proof variable), every other length stays the
    concrete number it is.  The replay must come back to the same shape with n -> n + 1 (n -> n + M when n had to be
    split as M * w + r: then M returns are replayed and w -> w + 1).  Earlier rules apply as in any proof."""
    import re
    src = inspect.getsource(RecSim.try_prove)
    a = src.index("        curL, curR = self.L[-self.W:], self.R[-self.W:]\n")
    b = src.index("        q, d = oq, od\n")
    setup = (
        "        _M, _r = split.get(0, (1, 0))\n"
        "        nv = 1\n"
        "        mins = [0]\n"
        "        for side, src, dst, av in ((0, oL, L, self._pa[0]), (1, oR, R, self._pa[1])):\n"
        "            for i, (s, c) in enumerate(src):\n"
        "                if av[i]:\n"
        "                    dst.append([s, Lin(c + av[i] * _r, {0: av[i] * _M})])\n"
        "                else:\n"
        "                    dst.append([s, c])\n")
    src = src[:a] + setup + src[b:]
    pat = re.compile(r"(all\(a\[0\] == b\[0\] for a, b in zip\(R, oR\)\):\n)( +)break\n")
    assert len(pat.findall(src)) == 1
    src = pat.sub(lambda mo: mo.group(1) + mo.group(2) + "self._gmatch += 1\n" + mo.group(2)
                  + "if self._gmatch >= self._gperiod:\n" + mo.group(2) + "    break\n", src)
    e = src.index("        deltas = [None] * nv\n")
    tail = (
        "        def _norm(x):\n"
        "            if isinstance(x, Lin):\n"
        "                aa = {k: v for k, v in x.a.items() if v}\n"
        "                return (x.c, tuple(sorted(aa.items())))\n"
        "            return (x, ())\n"
        "        for side, fin, src, av in ((0, L, oL, self._pa[0]), (1, R, oR, self._pa[1])):\n"
        "            for i, (s, c) in enumerate(fin):\n"
        "                if s != src[i][0]:\n"
        "                    raise ProofFail('sym')\n"
        "                if av[i]:\n"
        "                    want = Lin(src[i][1] + av[i] * (_r + _M), {0: av[i] * _M})\n"
        "                else:\n"
        "                    want = src[i][1]\n"
        "                if _norm(c) != _norm(want):\n"
        "                    raise ProofFail('param end')\n"
        "        return ('param', _M, _r, steps)\n")
    src = src[:e] + tail
    src = textwrap.dedent(src.replace("def try_prove(", "def try_prove_param(", 1))
    mod = sys.modules[RecSim.__module__]
    ns = dict(mod.__dict__)
    exec(compile(src, "<globcycle:try_prove_param>", "exec"), ns)
    return ns["try_prove_param"]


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
        self._ghook = None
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
                self.glastfail = str(e)
                rule = None
                if min(d1) >= 0 and self._strong(h, p, d1) and self._prove_param(s2, d1, p, gap):
                    self.gproved = ("param", self._pres)
                    self.gwhere = (n2, gap, p)
                    self.gstart = s2
                    self.gend = h[-1][2]
                    self.gparam = (d1, p) + self._pres
                    self.nonhalt = "global translated cycle, one-parameter family (period %d returns, %d macro steps, " \
                        "deltas %s, n split mod %d)" % (p, gap, [x for x in d1 if x], self._pres[0])
                    return
                self.gfails[fk] = self.gfails.get(fk, 0) + 1
                continue
            finally:
                self.maxloop = ml
            break
        if rule is None:
            return
        deltas, aff = rule[3], (rule[8] if len(rule) > 8 else None)
        cond = rule[7] if len(rule) > 7 else None
        if len(rule) > 9 and rule[9] is not None:
            # a one-cycle Collatz rule (split proof ending affine in w, e.g. x -> 3w + c): its `deltas` are not
            # the change of the lengths, and it does not repeat by itself
            forever = False
        elif aff is not None:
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

    _try_prove_param = None

    def _strong(self, h, p, d1, reps=4):
        """the same change at period p over `reps` periods (the one-parameter proof is costly)"""
        if len(h) < 1 + reps * p:
            return False
        for j in range(reps):
            a, b = h[-1 - (j + 1) * p][1], h[-1 - j * p][1]
            if [y - x for x, y in zip(a, b)] != d1:
                return False
        return True

    def _prove_param(self, s2, d1, p, gap):
        """the one-parameter proof (see _make_param_try_prove); True when it holds"""
        if GlobSim._try_prove_param is None:
            GlobSim._try_prove_param = _make_param_try_prove()
        oL, oR = s2[2], s2[3]
        it = iter(d1)
        self._pa = ([next(it) if c != INF else 0 for _, c in oL], [next(it) if c != INF else 0 for _, c in oR])
        split = {}
        ml = self.maxloop
        self.maxloop = self.gmaxloop
        try:
            while True:
                M = split.get(0, (1, 0))[0]
                self._gmatch = 0
                self._gperiod = p * M
                try:
                    res = GlobSim._try_prove_param(self, None, (s2[0], s2[1], oL, oR), gap * M, split)
                    self._pres = (res[1], res[2], res[3])
                    return True
                except NeedSplit as e:
                    if e.mod > 64 or e.mod <= M:
                        return False
                    split = {0: (e.mod, 0)}
                except ProofFail as e:
                    self.glastfail = "param: " + str(e)
                    return False
        finally:
            self.maxloop = ml

    def grun(self, max_macro, deadline=None):
        while self.nmacro < max_macro and self.halted is None and self.nonhalt is None and self.overflow is None:
            if deadline is not None and (self.nmacro & 1023) == 0 and time.time() > deadline:
                break
            self.run(self.nmacro + 1)
            if self.halted is None and self.nonhalt is None and self._is_sample():
                self.gcheck()
            self._lastd = self.d


def verify_hit(s, maxmacro=10 ** 8):
    """independent check of the proved rule at the run's own state: from the recorded start of the cycle, plain
    macro steps (no rules) must reach the state the rule predicts (every varying run moved by its delta, state,
    direction and every other run unchanged), with the step count the rule's polynomial gives"""
    try:
        from .rleaccel import Sim
        from .rleaccel_rec import Poly
    except ImportError:
        from rleaccel import Sim
        from rleaccel_rec import Poly
    rule = s.gproved
    deltas, P, home = rule[3], rule[4], rule[5]
    q, d, L, R = s.gstart[:4]
    xs = [(L if side == 0 else R)[i][1] for side, i in home]
    eL, eR = [r[:] for r in L], [r[:] for r in R]
    for v, (side, i) in enumerate(home):
        (eL if side == 0 else eR)[i][1] = xs[v] + deltas[v]
    st = P.subst({v: Poly.of(x) for v, x in enumerate(xs)}).const()
    v = Sim(s.machine, s.k, prove=False, back=s.back)
    v.q, v.d, v.L, v.R = q, d, [r[:] for r in L], [r[:] for r in R]
    while v.nmacro < maxmacro:
        v.run(v.nmacro + 1)
        if v.halted is not None or v.nonhalt is not None:
            return False
        if v.steps > st:
            return False
        if v.q == q and v.d == d and v.L == eL and v.R == eR:
            return v.steps == st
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
