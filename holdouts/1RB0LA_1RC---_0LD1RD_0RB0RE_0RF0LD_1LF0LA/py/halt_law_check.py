#!/usr/bin/env python3
"""The one distance that halts 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA (busycoq/parametric/Halt.v), and what else can.

1. Plain simulation: a walker with n = 1, 2 digits that lacks c to its maximum, g blanks and one marker 1^6.  It halts
   before the next restart exactly when g = 2 c + Z2(n) + 3.  As Z2(n) is even, this g is odd.
2. Jump simulation (sim2.cpp of the sibling folder) from a restart: a first gap within 20 cells of the walker's death distance, or just past its
   maximum (J = 0..8), then 1 to 4 random even gaps.  Even first gaps never halt.  Odd ones: 2 c + Z2 + d halts for
   d = 3 at once and for d = -5, 13 in a later round, J = 2 also later, and so does a first gap of 5.
   Even gaps can still lead to a halt later: the stack 0^6782 1^6 writes the odd gap 21351, which is d = 3 for the next walker.
3. The rounds of the real run (model of round_check.py): the odd gaps in which a walker reaches its maximum, their least
   |d - 3| / 4^n, and their remainders modulo 3 (d = -5 and 13 would need remainder 1).
usage: halt_law_check.py [rounds=1500]"""
import itertools, os, random, subprocess, sys, tempfile
from collections import Counter, defaultdict
from types import SimpleNamespace
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
MODEL = {}; exec(open(os.path.join(HERE, 'round_check.py')).read().split('real = int')[0], MODEL)    # the model without its main part
rc = SimpleNamespace(**MODEL)
TM = '1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA'
T = [[None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65) for x in (r[:3], r[3:])] for r in TM.split('_')]
M = rc.M; Z2 = lambda n: (8 * 4**n + 4) // 3
RESTART = '1110011101110111011011011101101'     # left of the head, blank tape beyond
SEED = '0^13 1^6 0^6 1^9 0^1 1^7'
def left(n, c):
    v = M(n) - c; ds = []
    for _ in range(n + 1): d = (v + 1) % 4 - 1; ds.append(d); v = (v - d) // 4
    if v or ds[0] == -1: return None                    # not a value of a walker
    toks = [3] + [t for d in ds[::-1] for t in ({-1: 2, 0: 2, 1: 3, 2: 3}[d], {-1: 3, 0: 2, 1: 3, 2: 2}[d])]
    return '1' * 90 + '0' + ''.join('0' + '1' * t for t in toks) + '01'
def plain(job):
    n, c, g = job; l = left(n, c); t = [0] * 60 + [int(x) for x in l + '0' * g + '111111'] + [0] * 3000
    q = 60 + len(l); s = 2; seed = [int(x) for x in RESTART]; k = len(seed)
    while True:
        r = T[s][t[q]]
        if r is None: return job, 'HALT'
        if s == 2 and q < 160 and t[q - k:q] == seed and not any(t[:q - k]): return job, 'RESTART'
        t[q] = r[0]; q += r[1]; s = r[2]
def steps(tape, head, limit):
    """plain run in state C from the cell head: steps until the halt, None if there is none within limit"""
    t = bytearray(60) + bytearray(int(x) for x in tape) + bytearray(60000); q = 60 + head; s = 2
    for n in range(limit):
        r = T[s][t[q]]
        if r is None: return n
        t[q] = r[0]; q += r[1]; s = r[2]
def steps_from_restart(gs):
    seed = ''.join(a * int(b) for a, b in (x.split('^') for x in SEED.split()))
    return steps(RESTART + seed + ''.join('0' * g + '111111' for g in gs), len(RESTART), 10**7)
def jump(exe, gs):
    r = SEED + ''.join(' 0^%d 1^6' % g for g in gs if g) if gs[0] else SEED + ' 1^6' + ''.join(' 0^%d 1^6' % g for g in gs[1:])
    L = ' '.join('%s^%d' % (a, len(list(b))) for a, b in itertools.groupby(RESTART))
    return subprocess.run([exe, TM, '3000000', 'x', L, r], capture_output=True, text=True, check=True).stdout.split()[0]
def main():
    ok = True
    jobs = [(n, c, g) for n in (1, 2) for c in range(4**(n + 1)) if left(n, c) and (n == 1 or c % 3 == 0) for g in range(2 * c + Z2(n) + 30)]
    with ProcessPoolExecutor(4) as ex: res = list(ex.map(plain, jobs, chunksize=50))
    bad = [j for j, r in res if (r == 'HALT') != (j[2] == 2 * j[1] + Z2(j[0]) + 3)]; ok &= not bad
    print('1.', len(res), 'walkers,', sum(r == 'HALT' for _, r in res), 'halts, exceptions to the distance:', bad)
    rnd = random.Random(3); c = M(6) - 5712; jobs = []
    for d in range(-6, 20): jobs += [('d', d, 6 + 2 * c + Z2(6) + d)] * 12
    for x in range(18): jobs += [('J', x / 2, 6 + 2 * c + x)] * 12
    for g in range(16): jobs += [('gap', g, g)] * 6
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, 'sim2')
        subprocess.run(['g++', '-O2', '-o', exe, os.path.join(HERE, '../../1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/sim2.cpp')], check=True)
        def go(j): return j, jump(exe, (j[2],) + tuple(2 * r.randrange(4, 10**r.randrange(2, 8)) for r in [random.Random(repr(j) + str(rnd.random()))] for _ in range(r.randrange(1, 5))))
        with ThreadPoolExecutor(4) as ex: out = list(ex.map(go, jobs))
    H = defaultdict(Counter)
    for (k, x, g), o in out: H[g % 2, k, x][o] += 1
    print('2. first gap even:', sum((v for k, v in H.items() if k[0] == 0), Counter()), '; odd, halting at', [(k[1], k[2], dict(v)) for k, v in H.items() if k[0] and v['HALT']])
    ok &= not any(v['HALT'] for k, v in H.items() if k[0] == 0)
    st = steps_from_restart((6782,)); ok &= st == 8082669
    tail = left(2, 20) + '0' * 84 + '1' * 6 + '0' * 6 + '1' * 9 + '0' + '1' * 13; h = steps(tail, len(left(2, 20)), 10**5); ok &= h == 4748
    print('   even gaps only: the stack 0^6782 1^6 halts', st, 'steps after the restart; a second walker into the tail 1^9 0 1^13:', h, 'steps')
    D = []; rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 1500; P = rc.norm([list(x) for x in rc.first_restart().R[::-1]])[6:]
    for k in range(1, rounds + 1):
        MODEL['GAPS'] = G = []; P = rc.predict(P)[0]
        D += [(n, zz - 2 * c - Z2(n), k) for n, I, c, zz in G if zz % 2 and I > c]
    print('3.', rounds, 'rounds:', len(D), 'odd gaps with the walker at its maximum; least |d - 3| / 4^n (level, round):',
          ', '.join('%.4f (%d, %d)' % (q / 1e4, n, k) for q, n, k in sorted((abs(d - 3) * 10**4 // 4**n, n, k) for n, d, k in D)[:4]), '; d mod 3:', dict(Counter(d % 3 for _, d, _ in D)))
    ok &= all(d % 3 == 0 and d != 3 for _, d, _ in D)
    print('ALL OK' if ok else 'BAD'); sys.exit(not ok)
if __name__ == '__main__': main()
