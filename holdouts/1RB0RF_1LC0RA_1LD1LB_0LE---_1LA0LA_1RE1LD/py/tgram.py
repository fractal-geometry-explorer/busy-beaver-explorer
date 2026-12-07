"""Exact acceleration of the block rules of 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD by one recursive object.

T = the run of a fresh head block (q, r) = (1, 0) sitting on an unbounded block of zeros.  Every block of zeros in
the run is born fresh (spawn_zp_odd, spawn_p_even, spawn_end_odd leave  ... Z(s) | 1, 0) and, while it lasts, the
rules only look at it and the blocks to its right, so its whole life is a prefix of T, cut where T would need more
than s zeros.  T is logged as its bottom events (every rule that changes the bottom block): (c_before, c_after,
blocks to the right, q, r, steps).  A block born with size s is then jumped to the first event with c_after >= s,
with s - c_before zeros left; T itself is computed with the same jump for its own sub-blocks (T is defined by its
own prefix).

usage: python3 tgram.py CYCLES [START]   (prints C(n) and the step of each cycle, as py/handsim.py does: the two agree
exactly, n and steps, on all cycles compared: 14 from START A, 22 from C and from E)"""
import sys, os, bisect
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import handsim
step, norm, Stuck = handsim.step, handsim.norm, handsim.Stuck
ZERO = ('spawn_zp_odd', 'spawn_p_even', 'spawn_end_odd')

class Tlog:
    def __init__(self):
        self.cb, self.ca, self.ev = [], [], []   # c_before, c_after, (above, q, r, steps_before, rule)
        BIG = 10 ** 9
        self.BIG = BIG
        self.w = [('O',), ('P', 5), ('Z', BIG)]; self.q, self.r, self.s = 1, 0, 0
        self.jumps = 0; self.nst = 0; self.births = {}
    def extend_to(self, target):
        """run T until its log covers c >= target"""
        while not self.ca or self.ca[-1] < target:
            if self.w[2][1] < 2 * target + 10 ** 6:   # keep the bottom unbounded in effect
                add = 4 * target + self.BIG
                self.w[2] = ('Z', self.w[2][1] + add); self.BIG += add
            w, q, r = self.w, self.q, self.r
            zb = w[2][1]; above = tuple(w[3:])
            w2, q2, r2, n, name = step(w, q, r); self.nst += 1
            w2 = norm(w2)
            if len(w2) < 3 or w2[2][0] != 'Z': raise RuntimeError('T left its block')
            if w2[2][1] != zb:
                c0 = self.BIG - zb; c1 = self.BIG - w2[2][1]
                self.cb.append(c0); self.ca.append(c1); self.ev.append((above, q, r, self.s, name))
            self.s += n
            if name in ZERO and len(w2) > 3:
                self.births[w2[-1][1]] = self.births.get(w2[-1][1], 0) + 1
            if name in ZERO and len(w2) > 3 and self.ca and w2[-1][1] <= self.ca[-1]:
                w2, q2, r2, ds = self.jump(w2, 3)
                self.s += ds
            self.w, self.q, self.r = w2, q2, r2
    def jump(self, w, minlen):
        """w ends with a fresh block Z(s), head (1, 0).  Return the configuration where the block's life leaves T."""
        s = w[-1][1]
        if len(w) - 1 < minlen: raise RuntimeError
        if not self.ca or self.ca[-1] < s:
            self.extend_to(s)   # only from the outer run; T itself never jumps past its own log
        j = bisect.bisect_left(self.ca, s)
        above, q, r, sb, name = self.ev[j]
        self.jumps += 1
        return norm(w[:-1] + [('Z', s - self.cb[j])] + list(above)), q, r, sb

def accel_run(T, start='A', ncyc=10, check=None, verbose=True):
    p0, s = {'A': (3, 39), 'C': (7, 126), 'E': (5, 76)}[start]
    w = [('O',), ('P', p0)]; q, r = 1, 0; c = 0; out = []; nst = 0
    births = []
    while c < ncyc:
        w2, q2, r2, n, name = step(w, q, r); nst += 1
        w2 = norm(w2); s += n
        if name in ZERO:
            births.append((w2[-1][1], name, c))
            # extending T inside a jump is fine: T's own log is independent of the caller
            w2, q2, r2, ds = T.jump(w2, 0); s += ds
        w, q, r = w2, q2, r2
        if not w and q == 1:
            c += 1; out.append((c, r - 1, s - 5))
            if verbose: print(f"cycle {c}: n = {r-1} at step {s-5} ({nst} rule applications here, T log {len(T.ca)} events, {T.nst} T rules, {T.jumps} jumps)", flush=True)
    return out, births

if __name__ == '__main__':
    T = Tlog()
    ncyc = int(sys.argv[1]); start = sys.argv[2] if len(sys.argv) > 2 else 'A'
    accel_run(T, start, ncyc)
