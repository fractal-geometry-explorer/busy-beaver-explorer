"""Reduced-orbit driver: the exact round map of leacc.Engine plus translated-cycle jumps.

If the cut-down keys of rounds i-2p..i-1 repeat with period p, every count is c + k*d along the period (exact by
linearity, since each key fixes one affine map), so m periods are jumped at once, as long as every count that
moves stays >= T; the step count of the jump is summed in closed form (it is quadratic in k per round).
"""
import sys, time, math, hashlib
sys.set_int_max_str_digits(0)
sys.path.insert(0, '/tmp/w')
from leacc import Engine, first_visit

def cyc_sum(S0, S1, S2, m):
    return m * S0 + m * (m - 1) // 2 * (S1 - S0) + m * (m - 1) * (m - 2) // 6 * (S2 - 2 * S1 + S0)

class Driver:
    def __init__(self, E, cfg, steps, pmax=400, minjump=4):
        self.E = E; self.cfg = cfg; self.steps = steps; self.rounds = 0; self.jumps = 0; self.jumped_rounds = 0
        self.hist = []  # (key, cfg)
        self.pmax = pmax; self.minjump = minjump; self.last = {}

    def key(self, c):
        return (c[0], c[1], c[2], self.E.cut(c[3]))

    def step(self):
        E = self.E
        c = self.cfg
        k = self.key(c)
        i = len(self.hist)
        self.hist.append((k, c))
        # try a cycle jump
        if self.try_jump(i, k): return 'ok'
        n = E.nxt(c)
        if n[0] != 'ok': return n
        self.cfg = n[1]; self.steps += n[2]; self.rounds += 1
        if len(self.hist) > 4 * self.pmax + 10:
            self.hist = self.hist[-2 * self.pmax - 5:]; self.last = {}
        return 'ok'

    def try_jump(self, i, k):
        H = self.hist; E = self.E; T = E.T
        for p in range(1, self.pmax + 1):
            if i - 2 * p < 0: break
            if H[i - p][0] != k: continue
            if any(H[i - p - j][0] != H[i - 2 * p - j][0] for j in range(0, p)): continue
            if any(H[i - j][0] != H[i - p - j][0] for j in range(1, p)): continue
            # deltas per phase
            phases = []
            m = None
            for j in range(p):
                a = H[i - 2 * p + j][1]; b = H[i - p + j][1]
                d = [y - x for x, y in zip(a[3], b[3])]
                phases.append((b, d))
                for x, dd in zip(b[3], d):
                    if dd < 0:
                        mm = (x - T) // (-dd)
                        m = mm if m is None else min(m, mm)
            if m is None:
                return False  # no decreasing count: an infinite translated cycle -> report
            if m < self.minjump: return False
            # steps: S(k) for k=0,1,2 relative to the period starting at H[i-p]
            S = [0, 0, 0]
            for (b, d) in phases:
                for kk in range(3):
                    cc = (b[0], b[1], b[2], tuple(x + kk * dd for x, dd in zip(b[3], d)))
                    r = E.nxt(cc)
                    assert r[0] == 'ok'
                    S[kk] += r[2]
            # we are at H[i] = period start k=1 (relative to H[i-p] as k=0); jump m periods from here
            # rounds from H[i] onwards correspond to k=1.. ; sum k=1..m
            tot = cyc_sum(S[0], S[1], S[2], m + 1) - S[0]
            b0, d0 = phases[0]
            cur = self.cfg
            self.cfg = (cur[0], cur[1], cur[2], tuple(x + m * dd for x, dd in zip(cur[3], d0)))
            self.steps += tot; self.rounds += m * p; self.jumps += 1; self.jumped_rounds += m * p
            self.hist = []
            return True
        return False

def l10(x): return x.bit_length() * math.log10(2) if x > 0 else 0

if __name__ == '__main__':
    M, LQ, W, R, TL = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), float(sys.argv[5])
    T = int(sys.argv[6]) if len(sys.argv) > 6 else 16
    E = Engine(M, LQ, W, T=T, P=2, maxst=10**8)
    c, st = first_visit(E)
    D = Driver(E, c, st)
    t0 = time.time(); it = 0
    while D.rounds < R and time.time() - t0 < TL:
        r = D.step(); it += 1
        if r != 'ok': print('STOP', r, D.cfg); break
        if it % 20000 == 0:
            print('it', it, 'rounds', D.rounds, 'jumps', D.jumps, 'len', len(D.cfg[3]), 'log10 max count %.1f' % l10(max(D.cfg[3] or (0,))),
                  'log10 steps %.2f' % l10(D.steps), 'keys', len(E.cache), round(time.time() - t0), flush=True)
    print('it', it, 'rounds', D.rounds, 'jumps', D.jumps, 'jumped rounds', D.jumped_rounds, 'log10 steps %.3f' % l10(D.steps), 'keys', len(E.cache))
    print('final', D.cfg[0], D.cfg[1], D.cfg[2], [round(l10(x), 1) if x > 10**6 else x for x in D.cfg[3]])
    print('steps sha256(hex)', hashlib.sha256(hex(D.steps).encode()).hexdigest()[:16], 'bits', D.steps.bit_length(), 'steps' , D.steps if D.steps.bit_length() < 200 else '')
