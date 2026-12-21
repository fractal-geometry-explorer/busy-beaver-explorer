"""Heuristic accelerator on bbtools.macro: linear extrapolation of left-end samples (unproved; for exploring).
usage: python3 hacc.py MACHINE K MAXSTEPS [-v]"""
import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/tools/py")
from bbtools.macro import MacroRun
from bbtools.machine import STATES
SMALL = 12
P = 12

def snap(run):
    r = tuple((x, c) for x, c in run.left[1:]) + (None,) + tuple((x, c) for x, c in reversed(run.right[1:]))
    key = (run.state,) + tuple(e if e is None else (e[0], e[1] if e[1] < SMALL else -1) for e in r)
    big = tuple(e[1] for e in r if e is not None and e[1] >= SMALL)
    return key, big, run.steps

def show(run):
    out = []
    for x, c in run.left[1:]:
        w = "".join(map(str, x))
        out.append(w if c == 1 else "%s^%d" % (w, c) if c < SMALL else "(%s)^%d" % (w, c))
    out.append(STATES[run.state] + "<")
    for x, c in reversed(run.right[1:]):
        w = "".join(map(str, x))
        out.append(w if c == 1 else "%s^%d" % (w, c) if c < SMALL else "(%s)^%d" % (w, c))
    return " ".join(out)

def find_jump(h, run):
    n = len(h)
    for p in range(1, P + 1):
        if n < 3 * p + 1: break
        a, b, c, d = h[-1], h[-1 - p], h[-1 - 2 * p], h[-1 - 3 * p]
        if not (a[0] == b[0] == c[0] == d[0]): continue
        if any(h[-1 - i][0] != h[-1 - i - p][0] or h[-1 - i - p][0] != h[-1 - i - 2 * p][0] for i in range(p)): continue
        d1 = tuple(x - y for x, y in zip(a[1], b[1])); d2 = tuple(x - y for x, y in zip(b[1], c[1])); d3 = tuple(x - y for x, y in zip(c[1], d[1]))
        if d1 != d2 or d2 != d3: continue
        s1, s2, s3 = a[2] - b[2], b[2] - c[2], c[2] - d[2]
        if s1 - s2 != s2 - s3: continue
        if not any(d1): continue
        ks = [(cnt - SMALL - 3 * (-dd)) // (-dd) for cnt, dd in zip(a[1], d1) if dd < 0]
        if not ks: return None
        k = min(ks)
        if k < 1: continue
        D = s1 - s2
        i = 0
        for e in run.left[1:] + list(reversed(run.right[1:])):
            if e[1] >= SMALL:
                e[1] += k * d1[i]; i += 1
        run.steps += k * s1 + D * k * (k + 1) // 2
        return (p, k, d1)
    return False

class H:
    def __init__(self, m, k):
        self.run = MacroRun(m, k); self.h0 = []; self.h1 = []
    def sample_step(self):
        """advance to the next left-end sample (with turn-level jumps on the way); False on halt"""
        r = self.run
        while True:
            d = r.dir
            if not r.step(): return False
            if r.dir == -1 and len(r.left) == 1:
                self.h0 = []
                return True
            if r.dir == -1 and d == 1:
                self.h0.append(snap(r))
                if len(self.h0) > 4 * P + 2: self.h0.pop(0)
                if find_jump(self.h0, r): self.h0 = []
    def go(self, maxsteps, cb=None, maxsamples=10**9):
        ns = 0
        while self.run.steps < maxsteps and ns < maxsamples:
            if not self.sample_step():
                print("HALT", self.run.steps); return
            ns += 1
            self.h1.append(snap(self.run))
            if len(self.h1) > 4 * P + 2: self.h1.pop(0)
            if cb: cb(self, None)
            j = find_jump(self.h1, self.run)
            if j:
                self.h1 = []
                if cb: cb(self, j)

if __name__ == "__main__":
    m, k, mx = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]); v = "-v" in sys.argv
    seen = set()
    def cb(h, j):
        if j:
            print("%.4e jump p=%d k=%d d=%s -> %s" % (h.run.steps, j[0], j[1], j[2], show(h.run)[:300]))
        elif v or h.h1[-1][0] not in seen:
            seen.add(h.h1[-1][0]); print("%d %s" % (h.run.steps, show(h.run)[:300]))
    H(m, k).go(mx, cb)
