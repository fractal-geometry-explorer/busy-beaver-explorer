"""The resets of 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB, read off the accelerated simulator rsim.py.

Runs `rsim.py` (holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py; exact per macro step, but its trip-level jumps
are validated against direct simulation, not proved) and stops at every visit of D to the left end of the tape
that the simulator does not jump over.  There the tape is a list of digits (see digits.py): the leading `0 1 1` is
the digit 1, every `0 0 1 1` starts a digit worth 1 plus the number of `0 1 1` after it.  Prints each reset, i.e.
each pair of consecutive visits that is not the simple round trip  [1, d2, ..., dk, n+1] -> [1, 2, d2, ..., dk, n]
(or several of them jumped at once), as `step -> step | before => after`, with runs of equal digits as d^k.

usage: python3 resets.py SECONDS [MAXWIDTH]     (MAXWIDTH: largest tape expanded at a visit, default 4*10^7 cells)
       python3 resets.py 300     # resets 1 to 9 (the ninth ends at step 1,495,263,935,938), and the end of the tenth
"""
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../../1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py"))
from rsim import RSim, Halt  # noqa: E402

M = "1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB"
DIG = re.compile(r"0011((?:011)*)")
MAXW = int(float(sys.argv[2])) if len(sys.argv) > 2 else 4 * 10 ** 7


def runs(ds):
    out = []
    for d in ds:
        if out and out[-1][0] == d:
            out[-1][1] += 1
        else:
            out.append([d, 1])
    return " ".join(f"{d}^{k}" if k > 1 else str(d) for d, k in out)


class Visits(RSim):
    """rsim with a hook: D on a new cell at the left end of the tape."""
    prev = None

    def edge(self, d):
        if d < 0 and not any("1" in it[0] for it in self.L):
            if self.s == 3:
                self.visit()
            self.buf[0:0] = [0]          # one fresh cell at a time, so that every left-end arrival is seen
            self.h += 1
            self.base -= 1
            return
        return super().edge(d)

    last = 0

    def visit(self):
        width = sum(len(w) * c for w, c in self.R) + len(self.buf)
        gap, self.last = self.steps - self.last, self.steps
        if width > MAXW:
            if gap > 100 * width:         # far more than a round trip: a reset (or a jump) since the last visit
                print(f"visit at step {self.steps} after a gap of {gap} steps; tape of {width} cells, not expanded",
                      flush=True)
            self.prev = None
            return
        t = ("".join(map(str, self.buf)) + "".join(w * c for w, c in reversed(self.R))).rstrip("0")
        m = re.fullmatch(r"0*11(011(?:0011(?:011)*)*)", t)
        if not m:
            return
        ds = [1] + [1 + len(g) // 3 for g in DIG.findall(m.group(1)[3:])]
        p = self.prev
        if p is not None:
            P = p[1]
            simple = len(ds) > len(P) and ds[-1] < P[-1] and P[-1] - ds[-1] == len(ds) - len(P) \
                and all(x == 2 for x in ds[1:len(ds) - len(P) + 1]) and ds[len(ds) - len(P) + 1:-1] == P[1:-1]
            if not simple:
                print(f"{p[0]} -> {self.steps} | {runs(P)} => {runs(ds)}", flush=True)
        self.prev = (self.steps, ds)


sim = Visits(M)
sim.KEEP = 32
t0 = time.time()
mile = 10 ** 6
try:
    while time.time() - t0 < float(sys.argv[1]):
        sim.run(mile)
        mile = int(mile * 1.3)
    print(f"no halt in the first {sim.steps} steps (rsim, {sim.njumps} trip jumps)")
except Halt:
    print(f"HALT at step {sim.steps}")
