"""Check sweeplist against a direct cell-by-cell run (tools/c/tapesteps.c): the engine is sampled at macro-step
boundaries and the direct run is stopped at the same step counts; state, head position and every cell must agree.

usage: python3 -m bbtools.sweeplist_check MACHINE K MACRO_STEPS [SAMPLES] [--tapeat PATH]"""
import os
import subprocess
import sys

try:
    from .sweeplist import SweepSim
except ImportError:
    from sweeplist import SweepSim

HERE = os.path.dirname(os.path.abspath(__file__))


def build_tapeat(path="/tmp/tapesteps"):
    src = os.path.join(HERE, "..", "..", "c", "tapesteps.c")
    if not os.path.exists(path) or os.path.getmtime(path) < os.path.getmtime(src):
        subprocess.check_call(["gcc", "-O2", "-o", path, src])
    return path


def engine_view(s):
    lc, rc = s.cells()
    if s.d == -1:   # moving left, the head is on the last cell of the left side
        lc = [0] * s.k + lc   # (blank padding in case the left side is empty)
        lc, rc = lc[:-1], lc[-1:] + rc
    l = "".join(map(str, lc)).lstrip("0")
    r = "".join(map(str, rc)).rstrip("0")
    return "%d %s %s|%s" % (s.steps, "ABCDEFGH"[s.state()], l, r)


def check(m, k, macro, samples=40, tapeat=None, maxsteps=3 * 10 ** 9, **kw):
    tapeat = tapeat or build_tapeat()
    s = SweepSim(m, k, **kw)
    every = max(1, macro // samples)
    views = []
    while s.nmacro < macro and s.halted is None and s.nonhalt is None and s.steps < maxsteps:
        s.run(max_macro=s.nmacro + every)
        if s.halted is None and s.nonhalt is None:
            views.append(engine_view(s))
    inp = "\n".join(v.split()[0] for v in views) + "\n"
    out = subprocess.run([tapeat, m], input=inp, capture_output=True, text=True).stdout.split("\n")
    bad = 0
    for v, o in zip(views, out):
        if v != o:
            bad += 1
            if bad <= 3:
                print("MISMATCH\n engine %s\n direct %s" % (v[:300], o[:300]))
    return len(views), bad, s


if __name__ == "__main__":
    m, ka, macro = sys.argv[1], sys.argv[2], int(float(sys.argv[3]))
    k, b, w = ka.partition("b")
    k = int(k)
    back = (int(w) if w else 1) if b else 0
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    nv, bad, s = check(m, k, macro, n, back=back)
    print("%s K=%d: %d samples, %d mismatches, last step %d, crossings %d units %d" % (m, k, nv, bad, s.steps, s.ncross, s.nunits))
