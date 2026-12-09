"""Loop acceleration for the F05 block-list simulator (hybrid.py / hybrid2.py), 9 December 2026.

Some unclean visits (seen in 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---, whose F0 = 0LD leaves gadgets) spend ~10^10
iterations of one bounce loop inside the run-length simulator: each iteration crosses the same runs in the same
states and only run lengths change.  This module detects such a loop and jumps over it exactly.

Why the jump is exact.  Between two moments with the same *signature* (state; every run's word, its length clamped
at M, its parity), with no nested visit and no F-event in between and fewer than M single steps, the simulator does
a sequence of operations that depends only on the signature: crossings depend on (state, literal cells, word) and
move a whole run (cost linear in its length); single steps touch only run ends, where only "length 1 or more" matters;
FastRLE's B-shortcut looks at the parity.  So one iteration is an affine map on the vector of run lengths (plus the
step counter and head position).  If three consecutive differences of the length vector are equal, the difference
vector is fixed by the linear part, so every later iteration adds the same vector, as long as the signature stays the
same, which holds while every changing length stays >= 2M (lengths that change by d even keep their parity; d is even
because the parities matched).  Steps per iteration are then linear in the iteration count; the head position moves
by a constant and must not reach the visit's left exit.

`install()` patches hybrid/hybrid2 so that every simulator they create is accelerated; `check` compares with the
plain code.
"""
import sys, os
import hybrid, hybrid2, rle

M = 256


class AccRLE(hybrid.FastRLE):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.lastn = 0
        self.nstep = 0          # single steps, cumulative
        self.runmin = 0         # lowest head position since the last snapshot
        self.segmins = []       # runmin of each segment between snapshots (any signature)
        self.hist = {}
        self.hctr = None
        self.jumps = 0

    def try_cross(self):
        r, l = self.right, self.left
        nr = r[-1][1] if r else 0
        nl = l[-1][1] if l else 0
        ok = super().try_cross()
        if ok:
            self.lastn = max(nr, nl)
        return ok

    def step(self):
        self.nstep += 1
        super().step()


def sig_counts(sim):
    sig = [sim.q, len(sim.left)]
    cnt = []
    for w, n in sim.left:
        sig.append((w, n if n < M else M, n & 1)); cnt.append(n)
    for w, n in sim.right:
        sig.append((w, n if n < M else M, n & 1)); cnt.append(n)
    return tuple(sig), cnt


def try_jump(sim, ctr, N=None, exit_left=None):
    """called after a crossing of a long run; maybe jump.  exit_left: the visit ends when pos < exit_left."""
    if sim.hctr != ctr or len(sim.hist) > 256 or len(sim.segmins) > 4096:
        sim.hist = {}; sim.segmins = []; sim.hctr = ctr
    sim.segmins.append(sim.runmin)
    sim.runmin = sim.pos
    key, cnt = sig_counts(sim)
    snap = (len(sim.segmins), sim.steps, sim.pos, cnt, sim.nstep)
    h = sim.hist.setdefault(key, [])
    h.append(snap)
    if len(h) > 4:
        del h[0]
    if len(h) < 4:
        return False
    c = [s[3] for s in h]
    if any(len(x) != len(c[0]) for x in c):
        return False
    d = [b - a for a, b in zip(c[2], c[3])]
    if all(x == 0 for x in d):
        return False
    for i in range(2):
        if [b - a for a, b in zip(c[i], c[i + 1])] != d:
            return False
    st = [s[1] for s in h]
    s0, s1, s2 = st[1] - st[0], st[2] - st[1], st[3] - st[2]
    D = s2 - s1
    if s1 - s0 != D:
        return False
    ps = [s[2] for s in h]
    dp = ps[3] - ps[2]
    if ps[2] - ps[1] != dp or ps[1] - ps[0] != dp:
        return False
    if h[3][4] - h[2][4] >= M:
        return False
    # lowest position in each of the last three iterations (relative to the iteration's start)
    mins = [min(sim.segmins[h[i][0]:h[i + 1][0]]) - ps[i] for i in range(3)]
    dm = mins[2] - mins[1]
    if mins[1] - mins[0] != dm:
        return False
    k = None
    for n, dd in zip(c[3], d):
        if dd < 0:
            kk = (n - 2 * M) // (-dd)
            k = kk if k is None else min(k, kk)
    if k is None:
        return False
    if exit_left is not None:
        # iteration j after the jump starts at ps[3] + j*dp and dips to that + mins[2] + (j+1)*dm  (affine in j)
        slope = dp + dm
        if slope < 0:
            k = min(k, (ps[3] + mins[2] + dm - exit_left - 2 * M) // (-slope))
    if N is not None:
        while k > 0 and sim.steps + k * s2 + D * k * (k + 1) // 2 >= N:
            k //= 2
    if k <= 2:
        return False
    i = 0
    for run in sim.left:
        run[1] += k * d[i]; i += 1
    for run in sim.right:
        run[1] += k * d[i]; i += 1
    sim.steps += k * s2 + D * k * (k + 1) // 2
    sim.pos += k * dp
    sim.jumps += 1
    sim.hist = {}; sim.segmins = []; sim.runmin = sim.pos
    return True


def near_long(sim):
    """a bounce loop next to a long run: one of the three runs nearest the head on either side is long"""
    l, r = sim.left, sim.right
    if len(l) + len(r) > 64:
        return False
    for run in l[-3:]:
        if run[1] >= M:
            return True
    for run in r[-3:]:
        if run[1] >= M:
            return True
    return False


def make_run(base):
    def _run(self, sim, t0, stop_left=False, depth=0, N=None, on_event=None):
        lastd = 0
        ctr = [0]
        while True:
            if N is not None and sim.steps >= N:
                return None
            if sim.q == 0 and lastd == -1 and sim.right and sim.right[-1][0][0] == 0 and sim.pos >= (1 if stop_left else -10 ** 18):
                l = rle.suffix_list(sim)
                res = None
                if l:
                    if on_event:
                        on_event(sim, l)
                    ctr[0] += 1
                    res = self.go(l, t0 + sim.steps, depth + 1)
                elif l is None and len(sim.right) > 3 and hybrid2.listlike(sim.right):
                    ctr[0] += 1
                    res = self.go_raw(hybrid2.freeze(sim.right), t0 + sim.steps, depth + 1)
                if res is not None:
                    st, pre, X, T = res
                    c = sim.pop_left()
                    if pre is None:
                        sim.right = [[w, n] for w, n in X]
                    else:
                        sim.right = hybrid.runs_of((pre, X))
                    sim.right.append([(c,), 1])
                    sim.pos -= 1
                    sim.steps += T
                    sim.q = st
                    lastd = -1
                    if stop_left and sim.pos < 0:
                        sim.pop_right()
                        return st, sim.right
                    if st == 5:
                        ctr[0] += 1
                        self.f_event(sim, t0)
                    continue
            p0, q0 = sim.pos, sim.q
            try:
                crossed = sim.try_cross()
                if not crossed:
                    sim.step()
            except rle.Halt:
                self.halted = t0 + sim.steps
                self.f_event(sim, t0, halt=True)
                return "halt"
            d = sim.pos - p0
            if d:
                lastd = 1 if d > 0 else -1
            if sim.pos < sim.runmin:
                sim.runmin = sim.pos
            if stop_left and sim.pos < 0:
                sim.pop_right()
                return sim.q, sim.right
            if not crossed and sim.q == 5 and q0 != 5:
                ctr[0] += 1
                self.f_event(sim, t0)
            if (crossed and sim.lastn >= M) or (not crossed and near_long(sim)):
                if try_jump(sim, ctr[0], N=N, exit_left=(0 if stop_left else None)):
                    self.stats["jumps"] = self.stats.get("jumps", 0) + 1
    return _run


def install():
    hybrid.FastRLE = AccRLE
    hybrid2.FastRLE = AccRLE
    hybrid2.Hybrid2._run = make_run(hybrid2.Hybrid2)
