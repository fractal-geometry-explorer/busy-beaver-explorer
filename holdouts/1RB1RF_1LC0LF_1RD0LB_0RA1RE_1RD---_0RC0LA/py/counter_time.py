#!/usr/bin/env python3
"""Time until the next carry leaves the counter, as a formula of the group list (27 December 2026).

The counter body is a word of digits a = 2.5, b = 2.1, c = 3.4, d = 4.3, fused digits f = 3.5 (a b fused with the wall
below it), walls w = 2.3 and runs of W = 2.2, read with the pass rules of the README. A carry reaches the lowest digit
every pass. Each digit is a small machine driven by the carries that reach it:

- without a wall below it, it steps a -> b -> c -> d -> a and passes the carry on d -> a and a -> b, so after m
  arrivals it has passed floor-like m/2 carries, with a phase given by its state;
- with a wall below it, the run between them is a timer that loses one copy on each b -> c; the arrival that finds
  the digit in b with an empty timer fuses it (b -> f, carry stops), the next one unfuses it (f -> b, carry passes)
  and moves the wall up, under the next digit, where the run between them becomes that digit's timer.

So the life of each digit, counted in its own arrivals, is a few arithmetic stretches cut by fuse events, and the
fuse events of a digit only depend on the digits below it. `timelines` builds them from the nearest digit up;
`passes_to_exit` then composes the inverses from the top down: the top digit must pass one carry, which needs
inv_top(1) arrivals, which the digit below must pass, and so on. The result is the number of passes, counting the
pass that does it, until a carry first leaves the top of the body.

    python3 counter_time.py check     # random bodies against xpass_fast -frames (about 20 s)
    python3 counter_time.py real      # real frames of startA and startE against their next overflows (about 1 min)

`check` compares the formula with the token pass (`spass` of lean/Scan.lean, as run by xpass_fast.cpp) on random
bodies under the top group 1.4, where a carry leaving the body is an overflow. `real` reads frames of the two runs
from blank tape and checks that, once the old tape is used up, the formula on the longest standard part next to the
head is a lower bound for the next overflow, exact when the left part is ready to overflow.
"""
import os, random, subprocess, sys

ST = 'abcd'
HERE = os.path.dirname(os.path.abspath(__file__))


def cnt(s, n, x):
    """Of arrivals 1..n at a digit in state s (no fuse), how many find it in state x."""
    off = (ST.index(x) - ST.index(s)) % 4
    return 0 if n <= off else (n - off - 1) // 4 + 1


class Life:
    """A digit's life in its own arrival count: normal stretches (m0, state, m1) and the arrivals that unfuse it."""
    def __init__(self):
        self.segs, self.unfuse = [], []

    def at(self, n):
        """(carries passed on, a -> b steps, b -> c steps) in the first n arrivals."""
        o = ab = bc = 0
        for m0, st, m1 in self.segs:
            if n <= m0:
                break
            k = min(n, m1) - m0
            ca = cnt(st, k, 'a')
            o += ca + cnt(st, k, 'd'); ab += ca; bc += cnt(st, k, 'b')
        return o + sum(1 for e in self.unfuse if n >= e), ab, bc

    def inv(self, r):
        """Fewest arrivals after which r carries have been passed on."""
        if r <= 0:
            return 0
        hi = 4 * r + 16
        while self.at(hi)[0] < r:
            hi *= 2
        lo = 0
        while lo < hi:
            mid = (lo + hi) // 2
            if self.at(mid)[0] >= r:
                hi = mid
            else:
                lo = mid + 1
        return lo


def life(state, timers, run0, walls_in, H=1 << 62):
    """state a-d or f; timers: the runs in front of each wall below the digit (the first one counts down);
    run0: the run from the last of those walls (or the digit) to the next digit Y; walls_in: (j, yab) = a wall comes
    up from Y at the digit's own arrival j, when Y has made yab a -> b steps in all."""
    L = Life(); m = 0; st = state; q = list(timers); below = run0; yprev = 0
    if st == 'f':
        L.unfuse.append(1); m = 1; st = 'b'
    arr = list(walls_in)

    def advance(st, m, j):
        nonlocal below
        if j > m:
            if q:
                q[0] -= cnt(st, j - m, 'b')
            else:
                below -= cnt(st, j - m, 'b')
            L.segs.append((m, st, j)); st = ST[(ST.index(st) + (j - m)) % 4]
        return st, max(m, j)

    while True:
        F = m + (1 - ST.index(st)) % 4 + 1 + 4 * q[0] if q else None   # the b-arrival that finds the timer empty
        nxt = arr[0][0] if arr else None
        if F is not None and (nxt is None or F <= nxt):
            L.segs.append((m, st, F - 1)); L.unfuse.append(F + 1); m = F + 1; st = 'b'; q.pop(0)
        elif nxt is not None:
            j, yab = arr.pop(0)
            st, m = advance(st, m, j)
            below += yab - yprev; yprev = yab
            q.append(below); below = 0
        else:
            L.segs.append((m, st, H)); return L


def parse(body):
    """body: tokens from the top down: 'a'..'d', 'f', 'w', ('W', n). Walls above the top digit are ignored."""
    digs = []
    for t in body:
        if isinstance(t, str) and t in 'abcdf':
            digs.append({'s': t, 'q': [], 'run': 0})
        elif not digs:
            continue
        elif t == 'w':
            digs[-1]['q'].append(digs[-1]['run']); digs[-1]['run'] = 0
        else:
            digs[-1]['run'] += t[1]
    return digs


def timelines(body):
    digs = parse(body); n = len(digs); lives = [None] * n
    for i in reversed(range(n)):
        walls_in = []
        if i + 1 < n:
            Y = lives[i + 1]
            for e in Y.unfuse:
                o, ab, _ = Y.at(e); walls_in.append((o, ab))
        lives[i] = life(digs[i]['s'], digs[i]['q'], digs[i]['run'], walls_in)
    return lives


def passes_to_exit(body):
    r = 1
    for L in timelines(body):
        r = L.inv(r)
    return r


def inv(s, r):
    """Arrivals a plain digit in state s needs to pass on r carries (`inv` in lean/Clock.lean)."""
    if r <= 0:
        return 0
    o = r % 2
    return {'a': 2 * r - o, 'd': 2 * r - 1 if o else 2 * r - 2, 'c': 2 * r if o else 2 * r - 1,
            'b': 2 * r + 1 if o else 2 * r}[s]


# the two (ghost state, lead) pairs of each digit kind (`Ga` ... `Gf` in lean/Clock.lean): G(R) = inv(ghost, R + lead)
KINDS = {'a': [('b', -1), ('d', 0)], 'b': [('a', 0), ('c', 0)], 'c': [('b', -1), ('d', 0)],
         'd': [('a', -1), ('c', -1)], 'f': [('b', -1), ('d', 0)]}


def potential(body):
    """The potential of lean/Clock.lean with the better bit for each digit: `run_pot` proves that the next
    potential - 1 passes stay inside the body."""
    R = 1
    for t in body:
        if isinstance(t, str) and t in KINDS:
            R = max([R] + [inv(v, R + d) for v, d in KINDS[t]])
    return R


# ---- checks -------------------------------------------------------------------------------------------------------
G = {'a': (2, 5), 'b': (2, 1), 'c': (3, 4), 'd': (4, 3), 'f': (3, 5), 'w': (2, 3)}


def fast():
    exe = os.path.join('/tmp', 'xpass_fast_ct')
    src = os.path.join(HERE, 'xpass_fast.cpp')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(['g++', '-O2', '-o', exe, src], check=True, capture_output=True)
    return exe


def frame(body, y, cap):
    gs = [(1, 4, 1)]
    for t in body:
        if isinstance(t, tuple):
            if t[1]:
                gs.append((2, 2, t[1]))
        else:
            gs.append(G[t] + (1,))
    return '%d %s %d %s' % (cap, y or '-', len(gs), ' '.join('%d %d %d' % g for g in gs))


def check():
    random.seed(20261227); cases = []
    for _ in range(4000):
        pw = random.choice([0, 0.3, 0.6]); body = []
        for _ in range(random.randint(1, 10)):
            body.append(('W', random.randint(0, 6)))
            if random.random() < pw:
                body += ['w', ('W', random.randint(0, 6))]
            body.append(random.choice('abcdf' if pw else 'abcd'))
        body.append(('W', random.randint(1, 4)))
        cases.append((body, random.choice(['', '0101'])))
    out = subprocess.run([fast(), '-frames'], input='\n'.join(frame(b, y, 10 ** 7) for b, y in cases) + '\n',
                         capture_output=True, text=True).stdout.split()
    bad = [(b, y, o) for (b, y), o in zip(cases, out) if o != str(passes_to_exit(b)) or potential(b) > int(o)]
    print('random bodies: %d of %d exact, Lean potential below it in all' % (len(cases) - len(bad), len(cases)))
    for b, y, o in bad[:5]:
        print('  MISS', o, passes_to_exit(b), y, b)
    return not bad and len(out) == len(cases)


def body_of(gs):
    """gs as xpass_fast prints it (farthest first); the longest run of standard groups next to the head."""
    body = []
    for p, q, n in reversed(gs):
        if (p, q) == (2, 2):
            body.append(('W', n))
        elif (p, q) in G.values():
            body += [k for k, v in G.items() if v == (p, q)] * n
        else:
            break
    return body[::-1]


def real():
    runs = {'A': ([20000, 10 ** 5, 10 ** 6, 3 * 10 ** 7, 9 * 10 ** 7], 94887320),
            'E': ([3400, 10 ** 5, 5 * 10 ** 6, 1.3 * 10 ** 7, 13988790], 13988797)}
    ok = True
    for S, (ats, ovf) in runs.items():
        ats = [int(t) for t in ats]
        out = subprocess.run([fast(), S, str(ats[-1] + 1), '-tok', '-at', ','.join(map(str, ats))],
                             capture_output=True, text=True).stdout
        for line in out.splitlines():
            if not line.startswith('AT '):
                continue
            w = line.split('|')[0].split(); t = int(w[1]); v = list(map(int, w[3:]))
            gs = [tuple(v[i:i + 3]) for i in range(0, len(v), 3)]
            b = body_of(gs); T = passes_to_exit(b); P = potential(b); nxt = ovf - t + 1
            good = P <= T <= nxt
            ok &= good
            print('%s pass %-9d next overflow after %-9d passes; formula %-9d %-11s Lean potential %d' % (
                S, t, nxt, T, 'exact' if T == nxt else ('lower bound' if good else 'WRONG'), P))
    return ok


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'check'
    good = check() if what == 'check' else real()
    print('OK' if good else 'FAILED')
    sys.exit(0 if good else 1)
