"""Late translated cyclers found inside the accelerated simulator (Lin's record test on the run-length tape).

`rleaccel_rec.RecSim` runs far (cycle jumps, rules of rules), so a translated cycler that only starts after 10^28
steps, or whose period is 10^27 steps, is reached in a modest number of macro steps.  This file adds the classic
record test to it, on the run-length coded tape instead of on cells:

  * a *right record event* is a moment when the head moves right and faces the blank end of the tape (R is only the
    infinite blank run); a left record event is the mirror image;
  * between two events the simulator tracks the deepest run of the far stack that was touched: a plain macro step
    reads only the top run (before the step) of the stack it moves into, a rule jump only the W runs of its window;
    so if the far stack never had fewer than m runs, runs 0 .. m-2 were not read or written, and the head never went
    left of the start of run m-1;
  * events are kept for comparison: the last 400 per side, and the events number 1, 2, 4, 8, ... (the last three
    of them), so a cycle that passes the record many times per period is still matched once such an anchor lies
    inside it;
  * two events t1 < t2 of the same macro state, both at the right end, whose tapes agree on that whole visited
    stretch measured from the record (the top n - 1 runs at t1 and t2 equal, run m-1 of t1 contained in a run of
    the same symbol at t2) satisfy Lin's condition: the machine from t2 on only sees the shifted copy of what it saw
    from t1, so it repeats the t1 -> t2 segment forever, shifted.  It never halts.

Nothing is guessed: the test compares concrete run lists of the exact simulated configuration, and it only claims
"not read" for runs that the simulator never touched.  The run up to t2 is the same exact accelerated run as
rleaccel_rec (cycle rules used only after their symbolic proof).

Trust level: trusted computation (Python).  tools/tests/test_tcrec.py checks the verdicts against direct runs on
ordinary translated cyclers and finds no verdict on halting machines.

usage: python3 tools/py/bbtools/tcrec.py MACHINE [K] [SECONDS] [--events=N] [--maxruns=N]
       K as in rleaccel_rec (e.g. 2, 3b, 2b2), default 1; K = multi tries the settings in SETTINGS in turn,
       SECONDS split evenly
"""
import os
import sys
import time

try:
    from .rleaccel_rec import RecSim, parse_k
    from .rleaccel import INF
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from rleaccel_rec import RecSim, parse_k  # noqa: E402
    from rleaccel import INF  # noqa: E402


class TCSim(RecSim):
    """RecSim with the record test.  After a non-halting verdict, `tc` holds
    (side, state, macro1, macro2, steps1, steps2, runs compared, shift in cells)."""

    def __init__(self, m, k=1, events=400, maxruns=200, **kw):
        super().__init__(m, k, **kw)
        self.tc = None
        self.nevents = events       # past events kept per side
        self.maxruns = maxruns      # longest visited stretch (in runs) that is compared
        # per side (0: right records, far stack L; 1: left records, far stack R)
        self._ev = ([], [])         # events: [state, nmacro, steps, cummin, suffix of the far stack, length, cells]
        self._anc = ([], [])        # anchors: the events number 2^j (the last 3), so any period is found eventually
        self._count = [0, 0]
        self._min = [None, None]    # least far-stack length since the last event of that side
        self.ntc_checks = 0

    def _touch(self):
        """record the current far-stack lengths (call before and after every step)"""
        for side, st in ((0, self.L), (1, self.R)):
            n = len(st)
            if self._min[side] is None or n < self._min[side]:
                self._min[side] = n

    def basic(self):
        self._touch()
        super().basic()
        self._touch()
        self._event()

    def apply_rule(self, rule):
        nL, nR = len(self.L), len(self.R)
        ok = super().apply_rule(rule)
        if ok:
            W = self.W
            for side, n in ((0, nL), (1, nR)):
                v = max(n - W, 1)       # a jump reads and writes only the W runs nearest the head
                if self._min[side] is None or v < self._min[side]:
                    self._min[side] = v
            self._touch()
            self._event()
        return ok

    def _event(self):
        if self.halted is not None or self.nonhalt is not None:
            return
        if self.d == 1 and len(self.R) == 1 and self.R[0][1] == INF:
            side, far = 0, self.L
        elif self.d == -1 and len(self.L) == 1 and self.L[0][1] == INF:
            side, far = 1, self.R
        else:
            return
        ev = self._ev[side]
        seg = self._min[side]
        self._min[side] = len(far)
        anc = self._anc[side]
        for e in ev + anc:
            if seg < e[3]:
                e[3] = seg
        q = self.q
        for e in list(reversed(ev)) + list(reversed(anc)):
            if e[0] != q:
                continue
            self.ntc_checks += 1
            m = e[3]                    # far stack never shorter than m runs since that event
            n1 = e[5] - (m - 1)         # runs m-1 .. top at that event
            if n1 > len(e[4]):
                continue                # not stored: stretch too long
            s1 = e[4][len(e[4]) - n1:]
            if n1 > len(far):
                continue
            s2 = far[len(far) - n1:]
            if s1[1:] != s2[1:] or s1[0][0] != s2[0][0]:
                continue
            c1, c2 = s1[0][1], s2[0][1]
            if c1 == INF and c2 != INF:
                continue
            if c1 != INF and c2 != INF and c2 < c1:
                continue
            shift = self._cells(far) - e[6]
            self.tc = (("right", "left")[side], self.state(), e[1], self.nmacro, e[2], self.steps, n1, shift)
            self.nonhalt = "translated cycle (record test)"
            return
        snap = [r[:] for r in far[-self.maxruns:]]
        e = [q, self.nmacro, self.steps, len(far), snap, len(far), self._cells(far)]
        ev.append(e)
        self._count[side] += 1
        c = self._count[side]
        if c & (c - 1) == 0:
            anc.append(list(e))
            if len(anc) > 3:
                anc.pop(0)
        if len(ev) > self.nevents:
            ev.pop(0)

    def _cells(self, far):
        return sum(c for _, c in far[1:]) * self.k


SETTINGS = ["1", "2", "3", "4", "5", "6", "2b", "3b", "4b", "6b"]


def run_one(m, lab, secs, events=400, maxruns=200):
    k, w = parse_k(lab)
    s = TCSim(m, k, back=w, events=events, maxruns=maxruns)
    t0 = time.time()
    while s.halted is None and s.nonhalt is None and s.overflow is None and time.time() - t0 < secs:
        s.run(s.nmacro + 2000)
    return s


def report(m, lab, s):
    import math
    line = "%s K=%s macro=%d steps=10^%.2f" % (m, lab, s.nmacro, math.log10(max(s.steps, 1)))
    if s.tc:
        side, q, m1, m2, s1, s2, n, shift = s.tc
        return line + (" NONHALT translated cycle, %s records, state %d, macro %d -> %d, steps %s -> %s (period %s), "
                       "%d runs compared, shift %d cells" % (side, q, m1, m2, s1, s2, s2 - s1, n, shift))
    if s.halted:
        return line + " HALT"
    if s.nonhalt:
        return line + " NONHALT " + s.nonhalt
    return line + " undecided"


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    opts = dict(a[2:].split("=", 1) for a in sys.argv[1:] if a.startswith("--") and "=" in a)
    m = args[0]
    lab = args[1] if len(args) > 1 else "1"
    secs = float(args[2]) if len(args) > 2 else 30
    labs = SETTINGS if lab == "multi" else [lab]
    for lb in labs:
        s = run_one(m, lb, secs / len(labs), int(opts.get("events", 400)), int(opts.get("maxruns", 200)))
        r = report(m, lb, s)
        print(r, flush=True)
        if s.halted or s.nonhalt:
            print("result", "HALT" if s.halted else "NONHALT")
            return
    print("result UNKNOWN")


if __name__ == "__main__":
    main()
