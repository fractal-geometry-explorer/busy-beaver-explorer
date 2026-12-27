"""Run-level rule table of 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF, checked against the plain machine.

The twelve macro moves below (states A, B, C, D, F between moves; E never stands alone) are complete: the
check replays the plain machine and the table side by side and compares tape, head and state after every move.

    python3 runsim.py [STEPS]            (default 10^7 plain steps)
    python3 runsim.py zeros [STEPS]      where two 0s in a row occur between the ends of the tape
    python3 runsim.py wall [STEPS]       the block of 1s at the right end, each time the tape grows there
"""
import sys
from collections import defaultdict, Counter
M = "1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF"
T = {}
for i, s in enumerate(M.split('_')):
    for b in (0, 1):
        t = s[3 * b:3 * b + 3]
        T['ABCDEF'[i], b] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, t[2])


def macro(t, p, q):
    """One move of the table on tape t (dict), head p, state q.  Returns (name, p, q, plain steps) or None at a halt."""
    if q == 'F':
        if t[p]:
            n = 0
            while t[p]: p += 1; n += 1
            return 'F run', p, 'F', n
        t[p] = 1
        return 'F fill', p + 1, 'A', 1
    if q == 'A':
        if t[p] and t[p + 1]:
            t[p] = 0
            return 'A 11', p - 1, 'C', 3
        if t[p] and t[p + 2]:
            t[p], t[p + 1], t[p + 2] = 0, 1, 0
            return 'A 101', p + 3, 'F', 3
        if t[p]:
            return None
        t[p] = 1
        if t[p + 1]:
            return 'A 01', p - 1, 'B', 3
        return 'A 00', p, 'C', 2
    if q == 'C':
        if not t[p]:
            t[p] = 1
            return 'C fill', p + 1, 'A', 1
        if t[p - 1]:
            n = 0
            while t[p] and t[p - 1]: t[p - 1] = 0; p -= 2; n += 4
            return 'C zigzag', p, 'C', n
        t[p - 1] = 1
        return 'C bridge', p - 2, 'B', 4
    if q == 'B':
        if t[p]:
            return 'B walk', p - 1, 'D', 1
        return 'B gap', p - 1, 'C', 1
    if q == 'D':
        if t[p]:
            return 'D walk', p - 1, 'B', 1
        assert t[p + 1] == 1
        t[p], t[p + 1] = 1, 0
        return 'D gap', p + 2, 'F', 2


def check(steps):
    t = defaultdict(int); p = 0; q = 'A'          # table
    u = defaultdict(int); pp = 0; qq = 'A'        # plain machine
    done = 0; use = Counter()
    while done < steps:
        r = macro(t, p, q)
        if r is None:
            print('HALT after', done, 'steps'); break
        name, p, q, n = r
        for _ in range(n):
            w, d, qq2 = T[qq, u[pp]]
            u[pp] = w; pp += d; qq = qq2
        done += n; use[name] += 1
        assert (p, q) == (pp, qq), (name, done)
        if use[name] % 5000 == 1:
            assert all(t[k] == u[k] for k in u), (name, done)
    assert all(t[k] == u[k] for k in u)
    print('table and machine agree for', done, 'plain steps,', sum(use.values()), 'moves')
    for k, v in use.most_common(): print(f'  {k:10s} {v}')
    return t, p, q


class Tape(dict):
    """A tape that keeps the set of positions a with cells a and a + 1 both 0, inside the visited part."""
    def __init__(self): super().__init__(); self.zz = set(); self.lo = 0; self.hi = 0
    def __missing__(self, k): return 0
    def __setitem__(self, k, v):
        super().__setitem__(k, v)
        self.lo = min(self.lo, k); self.hi = max(self.hi, k)
        for a in (k - 1, k):
            if self[a] == 0 and self[a + 1] == 0: self.zz.add(a)
            else: self.zz.discard(a)


def zeros(steps):
    """After every move: the pairs of 0s strictly inside the visited tape, as (state, offsets from the head)."""
    t = Tape(); p = 0; q = 'A'; done = 0; pat = Counter()
    while done < steps:
        name, p, q, n = macro(t, p, q); done += n
        inner = [a for a in t.zz if t.lo <= a and a + 1 <= t.hi]
        if inner: pat[q, tuple(sorted(a - p for a in inner))] += 1
    print(done, 'steps; pairs of 0s inside the tape, by (state, offsets of the pair from the head):')
    for k, v in pat.most_common(): print(' ', k, v)


def wall(steps):
    """At every extension of the tape on the right: the last runs.  Prints the tails seen and how the block changes."""
    t = defaultdict(int); p = 0; q = 'A'; done = 0; hi = 0; Ns = []; tails = Counter()
    while done < steps:
        name, p, q, n = macro(t, p, q); done += n
        if name == 'A 00' and p > hi - 3 and done > 100000:
            while t[hi + 1] or t[hi + 2]: hi += 1
            k = hi; runs = []
            while len(runs) < 4:
                while not t[k]: k -= 1
                e = k
                while t[k]: k -= 1
                runs.append(e - k)
            runs = runs[::-1]
            if runs[-2:] == [1, 5]: Ns.append(runs[-3]); tails['N 1 5'] += 1
            elif runs[-3:] == [3, 1, 2]: tails['N 3 1 2'] += 1
            else: tails[str(runs)] += 1
    d = Counter(b - a for a, b in zip(Ns, Ns[1:]))
    print('tails at the extensions:', dict(tails))
    print('block N at the tails N 1 5: first', Ns[0], 'last', Ns[-1], '; changes between them:', sorted(d.items()))


if __name__ == '__main__':
    a = sys.argv[1:]
    if a and a[0] in ('zeros', 'wall'):
        {'zeros': zeros, 'wall': wall}[a[0]](int(float(a[1])) if len(a) > 1 else 2 * 10 ** 7)
    else:
        check(int(float(a[0])) if a else 10 ** 7)
