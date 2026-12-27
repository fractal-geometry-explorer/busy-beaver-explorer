"""How often does a cycle halt?  A run-out of the second kind is put in front of random pieces of the real list, and every irregular block it
makes is followed until it halts the machine or comes to the front.

    g++ -O2 -o /tmp/life c/lifetimes.cpp
    python3 py/odometer/cycle_odds.py /tmp/life 1000 1200 1450        seeds 1000 to 1199, stop after 1450 s
    python3 py/odometer/cycle_odds.py /tmp/life 1059 1060 100         the seed that halts

A piece starts 300 to 900 blocks before the right end of the list at a random visit between 40,000 and 120,000.  The left end is set to 10 with a
first block of 1 or 5 words, which starts the run-out.  Run-outs of irregular blocks go through the exact macro, everything between them through
frontlist.py.  Blocks born during that time are left out, so an irregular block never meets them.  One seed gets 30 s."""
import collections, os, random, subprocess, sys, tempfile, time
from fractions import Fraction
from multiprocessing import Pool
from visits import Visits, tokens, from_macro, macro
from irregular import load
from frontlist import follow

LS = ['', '10', '110']; scale = lambda i: Fraction(6 * 4 ** i, 4)
irregular = lambda rows: [i for i, x in enumerate(rows) if x[2]]


class Broken(Exception):
    """a shortened list has a length that is not whole"""


def rows_of(state):
    return [[state[2][i], (x - x % 6) / scale(i), x % 6] for i, x in enumerate(state[4])]


def settle(L, n1, phi, rows, last, off, g, N, need=16):
    """the exact macro until the list model has held for some visits: (result, visits, state)"""
    k = len(rows); R = [y * scale(i) + o for i, (_, y, o) in enumerate(rows)]; c = g * scale(k)
    if any(x.denominator != 1 for x in R + [c]): raise Broken
    m = Visits(LS[L], n1, [r for r, _, _ in rows] + [last], [0] * (k + 1), [x.numerator for x in R], c.numerator + off, phi)
    for N in range(N, N + 241, 40):
        z, tapes = macro(tokens(m), N, 40)
        if z != 'ok': return z, len(tapes), None
        states = [from_macro(t) for t in tapes[-need - 1:]]; held = True
        for a, b in zip(states, states[1:]):
            q = Visits(*a)
            try: q.visit(); held &= q.state() == b
            except Exception: held = False
        if held: return 'ok', N, states[-1]
    raise Exception('not settled')


def one(job):
    life, seed = job; rnd = random.Random(seed); start = time.time(); events = []
    visit = 2 * rnd.randint(20000, 60000)
    with tempfile.TemporaryDirectory() as d:
        fn = os.path.join(d, 'list.txt')
        subprocess.run([life, '1000000', '1000000', fn, str(visit)], stdout=subprocess.DEVNULL); (_, _, _, phi, off, g), rows, last = load(fn)
    rows = rows[len(rows) - rnd.randint(300, 900):]; n1 = 1 + 4 * rnd.randint(0, 1)
    K = len(rows) - 24
    while rows[K][1] < 32000: K -= 1
    part = [list(x) for x in rows[K:]]; part[0][0] = rows[0][0]
    z, N, s = settle(1, n1, phi, part, last, off, g, 160)
    if z != 'ok': return seed, z, events
    what, vis, x = follow([0, 1, n1], rows[:K + 1], rows[K + 1][0], N + 1)      # it counts the run-out as a visit of its own
    L, n1, front = x; assert (what, vis, LS[L]) == ('stop', N + 1, s[0]); front.pop(); rows = front + rows_of(s); phi = s[6]
    while irregular(rows):
        if time.time() - start > 30: return seed, 'time', events
        I = irregular(rows); rows = rows[:I[-1] + 30]; passed = []
        what, vis, x = follow([0, L, n1], rows, 2, passed=passed); events += [('front',) + q for q in passed]
        if what == 'gone': return seed, 'no halt', events
        back = min(vis, 9); vis -= back
        _, _, (L, n1, rows) = follow([0, L, n1], rows, 2, vis, []); rows.pop(); phi ^= vis % 2
        P = min(irregular(rows), key=lambda i: rows[i][1]); events.append(('between walls', P, rows[P][2]))
        lo = 0 if P <= 14 else P - 10
        try: z, N, s = settle(L, n1, phi, rows[lo:], 1, 0 if phi else -1, Fraction(8), 60)
        except Broken: lo = 0; z, N, s = settle(L, n1, phi, rows, 1, 0 if phi else -1, Fraction(8), 60)
        if z != 'ok': return seed, z, events
        if lo:
            _, _, (L, n1, front) = follow([0, L, n1], rows[:lo], rows[lo][0], N, []); assert LS[L] == s[0]; front.pop(); rows = front + rows_of(s)
        else: L, n1, rows = LS.index(s[0]), s[1], rows_of(s)
        phi = s[6]
    return seed, 'no halt', events


if __name__ == '__main__':
    life, a, b, limit = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); count = collections.Counter(); start = time.time()
    with Pool(4) as pool:
        for seed, z, events in pool.imap_unordered(one, [(life, s) for s in range(a, b)]):
            count[z] += 1; print(seed, z, *events[-6:], flush=True)
            if time.time() - start > limit: pool.terminate(); break
    print(dict(count))
