"""Window CTL with a parity rule, for 1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC.

Automaton states on each side are windows of K cells (as bbtools/ctl.py, read outward from the head, `#` = blank
from here on).  The language of a window W: streams starting with W in which every run of 1s that lies entirely
beyond the first K cells, or that starts inside W after a 0 and ends beyond it, and is closed by a 0, has odd length.
Equivalently: the window automaton, without the edges W -x-> W' where W's trailing run of 1s (begun after a 0 inside
W) has even length and W'[K-1] = 0.

The search starts from a concrete configuration (default: the run from blank tape after T0 steps) and grows
windows and abstract configurations until closed, as ctl.search.
"""
import sys
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '../../../tools/py'))
from collections import deque
from bbtools.ctl import canon, val, H
from bbtools import ctl
from bbtools.machine import Machine

def trail_even(W):
    """W's trailing run of 1s began after a 0 inside W and has even length (so a 0 next would close an even run)."""
    K = len(W); j = 0
    while j < K and W[K - 1 - j] == 1:
        j += 1
    if j == K or j == 0:
        return False
    return W[K - 1 - j] == 0 and j % 2 == 0

class WAuto:
    def __init__(self, windows):
        self.windows = list(windows)
        self.index = {w: i for i, w in enumerate(self.windows)}
        K = len(self.windows[0]); self.K = K
        self.edges = []
        self._succ = {}
        byprefix = {}
        for j, w2 in enumerate(self.windows):
            byprefix.setdefault(w2[:K - 1], []).append(j)
        for i, w in enumerate(self.windows):
            x = val(w[0])
            # w = canon(x + w2[:K-1]): w2[:K-1] must be w[1:] (up to canon of '#' runs)
            for pre in {w[1:]} | ({tuple(0 if c == H else c for c in w[1:])} if H in w[1:] else set()):
                for j in byprefix.get(pre, []):
                    w2 = self.windows[j]
                    if canon((x,) + w2[:K - 1]) == w and not (trail_even(w) and w2[K - 1] == 0):
                        self.edges.append((i, x, j))
        self.edges = sorted(set(self.edges))
        self.acc = [self.index[(H,) * K]] if (H,) * K in self.index else []
        self._pops = {}; self._preds = {}
        for (a, x, b) in self.edges:
            self._preds.setdefault((b, x), []).append(a)
    def pops(self, q):
        if q not in self._pops:
            out = [(x, q2) for (q1, x, q2) in self.edges if q1 == q]
            if q in self.acc:
                out.append((0, q))
            self._pops[q] = out
        return self._pops[q]
    def preds(self, q, x):
        return self._preds.get((q, x), [])
    def blank_only(self):
        B = set(range(len(self.windows)))
        changed = True
        while changed:
            changed = False
            for (q1, x, q2) in self.edges:
                if q1 in B and (x == 1 or q2 not in B):
                    B.discard(q1); changed = True
        return sorted(B)

def win(cells, K):
    cells = list(cells)
    while cells and cells[-1] == 0:
        cells.pop()
    return canon(tuple(cells[:K]) + (H,) * max(0, K - len(cells))), cells

def side_windows(cells, K):
    w, cells = win(cells, K)
    return [win(cells[i:], K)[0] for i in range(len(cells) + 1)]

def push(A, q, w, K, need):
    W = A.windows[q]
    p = canon((w,) + W[:K - 1])
    if trail_even(p) and W[K - 1] == 0:
        need.add(('FAIL', p, W)); return None
    if p not in A.index:
        need.add(p); return None
    return A.index[p]

def search(machine, K, starts, max_rounds=400):
    m = Machine.parse(machine)
    WL, WR = set(), set()
    for (s, left, right) in starts:
        WL |= set(side_windows(left, K)); WR |= set(side_windows(right, K))
    WL.add((H,) * K); WR.add((H,) * K)
    for rnd in range(max_rounds):
        AL, AR = WAuto(sorted(WL)), WAuto(sorted(WR))
        seen = set()
        for (s, left, right) in starts:
            seen.add((s, AL.index[win(left, K)[0]], AR.index[win(right, K)[0]]))
        todo = deque(seen); needL = set(); needR = set()
        while todo:
            s, ql, qr = todo.popleft()
            for x, qr2 in AR.pops(qr):
                t = m.table[s][x]
                if t is None:
                    continue
                w, d, s2 = t
                outs = []
                if d == 1:
                    p = push(AL, ql, w, K, needL)
                    if p is None: continue
                    outs.append((s2, p, qr2))
                else:
                    p1 = push(AR, qr2, w, K, needR)
                    if p1 is None: continue
                    for y, ql2 in AL.pops(ql):
                        p0 = push(AR, p1, y, K, needR)
                        if p0 is None: continue
                        outs.append((s2, ql2, p0))
                for n in outs:
                    if n not in seen:
                        seen.add(n); todo.append(n)
        bad = [n for n in needL | needR if n[0] == 'FAIL']
        if bad:
            def sh(w): return "".join('#' if c == H else str(c) for c in w)
            print("parity broken: pushing gives", [(sh(a), sh(b)) for _, a, b in bad[:6]], file=sys.stderr)
            return None
        if not needL and not needR:
            return AL, AR, sorted(seen)
        WL |= needL; WR |= needR
        print("round", rnd, len(WL), len(WR), len(seen), file=sys.stderr, flush=True)
    raise RuntimeError("no closed set")

def simulate(machine, T):
    m = Machine.parse(machine)
    tape = {}; pos = 0; s = 0
    for t in range(T):
        x = tape.get(pos, 0); tr = m.table[s][x]
        w, d, s2 = tr
        tape[pos] = w; pos += 1 if d == 1 else -1; s = s2
    lo = min(tape) if tape else 0; hi = max(tape) if tape else 0
    left = [tape.get(i, 0) for i in range(pos - 1, lo - 1, -1)]
    right = [tape.get(i, 0) for i in range(pos, hi + 1)]
    return (s, left, right)

if __name__ == "__main__":
    M = "1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC"
    K = int(sys.argv[1]); T0 = int(sys.argv[2])
    start = simulate(M, T0)
    r = search(M, K, [start])
    if r is None:
        sys.exit(1)
    AL, AR, S = r
    print("K=%d T0=%d: %d left windows, %d right windows, %d abstract configurations" % (K, T0, len(AL.windows), len(AR.windows), len(S)))
    hs = ctl.halting(M, AR, S)
    from collections import Counter
    def sh(w): return "".join('#' if c == H else str(c) for c in w)
    print("halting abstract configurations:", len(hs))
    for k, v in sorted(Counter(sh(AL.windows[ql]) for (s, ql, qr, x, qr2) in hs).items()):
        print("  left window", k, v)
