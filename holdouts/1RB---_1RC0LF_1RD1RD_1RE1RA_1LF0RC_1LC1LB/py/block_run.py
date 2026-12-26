#!/usr/bin/env python3
"""The run of 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB on lists of blocks.

1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD--- is the same table with other state names (A B C D E F here are F D E A B C
there), so its block-list simulator (../1RB1RF_.../py/blocksim.py) runs this machine too.  A round tape is a list of
blocks of 1s separated by single 0s, a last block of length 1, and the head in state D on the first blank right of it.
Blank tape gives the round tape `3 2 1` at step 25.

usage:
  block_run.py check [STEPS]     every round tape of the direct run from blank tape against the simulator (default 8e6)
  block_run.py run SECONDS       run the rounds from `3 2 1`; one line for each time the head is rebuilt
  block_run.py surplus K ...     the first K blocks of the list of round 1040, then n = 0 ... 119 blocks of 2: which lists halt in their
                                 first round? (H halt, . the round ends, ? no end found)
  block_run.py settled K SECONDS the first K blocks, then 4 to 24 random digit blocks and a 5, so no blocks of 2 to start with; 200 rounds:
                                 how many of these lists halt?
  block_run.py capacity SECONDS  after each rebuild: log2 of the number of calls that the first blocks of the list take before the head
                                 is reached; its highest value along the list and the lowest value after that
  block_run.py arrivals SECONDS  for each rebuild from round 1036 on: how often do calls made further right get through to
                                 the first K blocks, K = 52, 100, ..., and how many calls are asked for there in total?
"""
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---', 'py'))
import blocksim as b  # noqa: E402

START = [3, 2]


def direct_rounds(steps):
    """round tapes of this machine's run from blank tape, by plain simulation (its state A is F in blocksim's table)"""
    cells = [0]*4096
    h = hi = 2048
    q = b.F
    out = []
    for n in range(1, steps+1):
        t = b.T[(q, cells[h])]
        if t is None:
            raise b.Halt(n)
        cells[h] = t[0]
        h += t[1]
        q = t[2]
        hi = max(hi, h)
        if h == hi and q == b.A and cells[h] == 0 and cells[h-1] == 1 and cells[h-2] == 0:
            p = b.parse(cells[:h], True)
            if p is not None:
                out.append((n, p[:-1]))
    return out


def check(steps):
    rows = direct_rounds(steps)
    assert rows[0] == (25, START)
    bad = sum(b.round_(x[1]) != y[1] for x, y in zip(rows, rows[1:]))
    print('%d rounds compared (steps 25 to %d), %d mismatches' % (len(rows)-1, rows[-1][0], bad))
    return bad


def common(x, y):
    k = 0
    while k < min(len(x), len(y)) and x[k] == y[k]:
        k += 1
    return k


def run(seconds):
    b.GLIMIT = 10**8
    L = START
    i = best = 0
    before = []
    t0 = time.time()
    while time.time()-t0 < seconds:
        a = b.STAT['abn']
        k = 0
        while k < len(L) and L[-1-k] == 2:
            k += 1
        try:
            N = b.round_(L)
        except b.Halt:
            print('HALT in round', i, L)
            return 1
        if b.STAT['abn'] == a:
            best = max(best, k)          # a round by the rules alone on a list ending in k blocks of 2: more than 2^k steps
        if L[:3] == [15, 5, 5]:          # the last of the three rounds that rebuild the head
            print('round %d: list of %d blocks, rebuilt to %d, the first %d as after the last rebuild; more than 2^%d steps so far (%.0f s)'
                  % (i, len(L), len(N), common(N, before), best, time.time()-t0), flush=True)
            before = N
        L = N
        i += 1
    print('%d rounds, no halt, more than 2^%d steps; list of %d blocks' % (i, best, len(L)))
    return 0


def fixed_part():
    L = START
    for _ in range(1040):
        L = b.round_(L)
    return L


def surplus(Ks):
    b.GLIMIT = 10**8
    P = fixed_part()
    b.GLIMIT = 300000
    for K in Ks:
        s = ''
        for n in range(120):
            try:
                b.round_(P[:K] + [2]*n)
                s += '.'
            except b.Halt:
                s += 'H'
            except b.Budget:
                s += '?'
        print('K=%d  %s' % (K, s), flush=True)
    return 0


def settled(K, seconds):
    b.GLIMIT = 10**8
    P = fixed_part()[:K]
    b.GLIMIT = 200000
    random.seed(K)
    n = halts = cycles = 0
    t0 = time.time()
    while time.time()-t0 < seconds:
        L = P + [random.choice([2, 5, 8, 11, 14, 17]) for _ in range(random.randint(4, 24))] + [5]
        n += 1
        try:
            for _ in range(200):
                cycles += L[:3] == [15, 5, 5]
                L = b.round_(L)
        except b.Halt:
            halts += 1
        except b.Budget:
            pass
    print('K=%d: %d of %d lists halt within 200 rounds; the head was rebuilt %d times' % (K, halts, n, cycles))
    return 0


def capacity(seconds):
    b.GLIMIT = 10**8
    L = START
    i = 0
    t0 = time.time()
    while time.time()-t0 < seconds:
        N = b.round_(L)
        if L[:3] == [15, 5, 5] and i > 60:
            c = []
            for j in range(8, len(N)+1, max(1, len(N)//60)):
                try:
                    b.applyP(N[:j], 1 << 30000, 0)
                except b.Abn as e:
                    if len(e.w0) <= 3:                # the calls reached the head, not a block of length 0 mod 3 further right
                        c.append((e.done.bit_length(), j))
            top, at = max(c)
            low = min(x for x, j in c if j >= at)
            print('round %d: %d blocks, highest %d (at block %d), then down to %d; %.2f and %.2f per block'
                  % (i, len(N), top, at, low, top/len(N), low/len(N)), flush=True)
        L = N
        i += 1
    return 0


def arrivals(seconds):
    b.GLIMIT = 10**8
    b.WATCH = (52, 100, 150, 200, 300, 500)
    apply_rules = b.applyP
    log = []

    def logged(L, N, p):
        b.ARRIVED.clear()
        n = len(L)
        try:
            return apply_rules(L, N, p)
        finally:
            log.append((n, dict(b.ARRIVED)))
    b.applyP = logged
    L = START
    i = 0
    t0 = time.time()
    while time.time()-t0 < seconds:
        del log[:]
        N = b.round_(L)
        if L[:3] == [15, 5, 5] and i > 1036:
            # the first two entries are the calls that bring the head down
            print('round %d, rebuilt to %d blocks:' % (i, len(N)), end='')
            for K in b.WATCH:
                x = [d[K] for n, d in log[2:] if n > K and K in d]
                print('  K=%d: %d times, 2^%d calls' % (K, len(x), sum(x).bit_length()-1), end='')
            print(flush=True)
        L = N
        i += 1
    return 0


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['check']:
        sys.exit(1 if check(int(float(a[1])) if len(a) > 1 else 8*10**6) else 0)
    if a[:1] == ['run'] and len(a) == 2:
        sys.exit(run(float(a[1])))
    if a[:1] == ['surplus'] and len(a) > 1:
        sys.exit(surplus(map(int, a[1:])))
    if a[:1] == ['settled'] and len(a) == 3:
        sys.exit(settled(int(a[1]), float(a[2])))
    if a[:1] == ['capacity'] and len(a) == 2:
        sys.exit(capacity(float(a[1])))
    if a[:1] == ['arrivals'] and len(a) == 2:
        sys.exit(arrivals(float(a[1])))
    sys.exit(__doc__)
