"""Accelerated run of the base-4 countdown (py/macro.py) with closed-form odometer jumps (odojump.jump) and
short translated cycles (the wall: 3 moves, block -2, n +6) jumped by linearity.

usage: python3 odorun.py MACHINE SECONDS [test MOVES]
"""
import sys, os, time, math, hashlib
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macro as M
import odojump as J

TC = 8      # counts below TC are part of the key


def key(st):
    n, xs, ss, tail = st
    return (tuple(ss), tail, tuple(x if x < TC else TC + (x % 2) for x in xs), n % 2)


def vec(st):
    return [st[0]] + list(st[1])


class Run:
    def __init__(self, st, steps, pmax=8):
        self.st = st; self.steps = steps; self.moves = 0; self.events = 0
        self.nj = 0; self.jt = 0; self.nc = 0; self.ct = 0
        self.h = []   # (key, vec, steps of the move from it, is_event)
        self.pmax = pmax

    def cycle(self):
        h = self.h; L = len(h)
        for p in range(1, self.pmax + 1):
            if L < 3 * p: break
            ks = [x[0] for x in h[L - 3 * p:]]
            if ks[:p] != ks[p:2 * p] or ks[:p] != ks[2 * p:]: continue
            if any(x[3] for x in h[L - 3 * p:]): continue
            if key(self.st) != ks[0]: continue
            # deltas between consecutive periods, per phase
            cur = vec(self.st)
            ph = [x[1] for x in h[L - p:]]          # states of the last period
            phm = [x[1] for x in h[L - 2 * p:L - p]]
            phm2 = [x[1] for x in h[L - 3 * p:L - 2 * p]]
            ds = [[b - a for a, b in zip(u, v)] for u, v in zip(phm, ph)]
            ds2 = [[b - a for a, b in zip(u, v)] for u, v in zip(phm2, phm)]
            if ds != ds2: continue
            S = [sum(x[2] for x in h[L - 3 * p + q * p: L - 2 * p + q * p]) for q in range(3)]
            if S[2] - 2 * S[1] + S[0] != 0: continue
            m = None
            for v, d in zip(ph + [cur], ds + [ds[0]]):
                for x, dd in zip(v[1:], d[1:]):
                    if dd < 0:
                        mm = (x - TC - 2) // (-dd)
                        m = mm if m is None else min(m, mm)
            if m is None or m < 2: return False
            # from cur (start of a new period), m more periods
            S3 = S[2] + (S[2] - S[1])      # steps of the period starting at cur
            dS = S[2] - S[1]
            tot = m * S3 + dS * (m * (m - 1) // 2)
            d0 = ds[0]
            self.st[0] += m * d0[0]
            self.st[1] = [x + m * d for x, d in zip(self.st[1], d0[1:])]
            self.steps += tot; self.moves += m * p; self.nc += 1; self.ct += m * p
            self.h = []
            return True
        return False

    def step(self):
        r = J.jump(self.st)
        if r is not None:
            N, s = r
            self.steps += s; self.moves += N; self.nj += 1; self.jt += N; self.h = []
            return 'ok'
        if self.cycle(): return 'ok'
        k = key(self.st); v = vec(self.st)
        d, e = M.move(self.st)
        if isinstance(d, tuple): return d
        self.steps += d; self.moves += 1; self.events += e
        self.h.append((k, v, d, e))
        if len(self.h) > 6 * self.pmax: del self.h[:len(self.h) - 3 * self.pmax]
        return 'ok'


def l10(x): return x.bit_length() * math.log10(2) if x > 0 else 0


def start():
    t, n, w = M.START
    return M.state(n, w), t


def main():
    mach = sys.argv[1]; M.use_machine(mach)
    TL = float(sys.argv[2])
    st, t = start()
    if len(sys.argv) > 3 and sys.argv[3] == 'test':
        NM = int(sys.argv[4])
        ref = {}
        s2 = [st[0], st[1][:], st[2][:], st[3]]; tt = t
        for i in range(NM):
            d, e = M.move(s2); tt += d
            ref[i + 1] = (s2[0], hash(M.tostr(s2[1], s2[2], s2[3])), tt)
        R = Run(st, t); chk = 0
        while R.moves < NM - 50:
            R.step()
            if R.moves in ref:
                assert ref[R.moves] == (R.st[0], hash(M.tostr(R.st[1], R.st[2], R.st[3])), R.steps), ('mismatch at move', R.moves)
                chk += 1
        print('test ok: compared', chk, 'states; jumps', R.nj, 'ticks', R.jt, 'cycles', R.nc, 'moves', R.ct, 'events', R.events, 'of', R.moves)
        return
    R = Run(st, t); t0 = time.time(); last = t0; it = 0
    while time.time() - t0 < TL:
        r = R.step(); it += 1
        if r != 'ok': print('HALT-EVENT', r, R.st[:1], R.steps); break
        if time.time() - last > 30:
            last = time.time()
            print('t %d it %d moves %.4g log10 steps %.2f events %d jumps %d (ticks %.3g) cycles %d K %d xs %s' % (
                time.time() - t0, it, R.moves, l10(R.steps), R.events, R.nj, R.jt, R.nc, len(R.st[1]),
                [x if x < 10**9 else 'e%d' % int(l10(x)) for x in R.st[1]][:40]), flush=True)
    print('END it', it, 'moves', R.moves, 'log10 steps %.3f' % l10(R.steps), 'events', R.events, 'jumps', R.nj, 'cycles', R.nc)
    print('n bits', R.st[0].bit_length(), 'xs', [x if x < 10**9 else 'e%d' % int(l10(x)) for x in R.st[1]], 'ss', R.st[2], 'tail', R.st[3])
    print('steps sha256(hex)', hashlib.sha256(hex(R.steps).encode()).hexdigest()[:16], 'leading', str(R.steps)[:14] if R.steps.bit_length() < 10**6 else '')


if __name__ == '__main__':
    main()
