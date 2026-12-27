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


LONG = 32000                                                          # a lifetime no exact stretch reaches


def exact(L, n1, rows, last, place, run, extra=0):
    """An exact stretch around `place` on a shortened list, put back into the full one: (result, L, n1, rows, phase, visits).
    run(rows, last) is the exact macro.  Kept: block 0 (the next first block), every block that could run out in the stretch, and all from ten places
    before `place` on.  The blocks left out only lose moves, which follow does; both ways must agree on the first block and on block lo.
    extra: 1 if the stretch starts with a run-out of the second kind, a visit of its own in follow."""
    lo = place - 10
    while lo > 1 and (rows[lo][1] < LONG or rows[lo][2]): lo -= 1
    if lo > 1:
        short = [rows[0]] + [r for r in rows[1:lo] if r[1] < LONG]
        try: z, N, s = run(short + rows[lo:], last)
        except Broken: z = None
        if z not in (None, 'ok'): return z, 0, 0, [], 0, N
        if z:
            ends = [follow([0, L, n1], r + [rows[lo]], rows[lo + 1][0], N + extra, []) for r in (rows[:lo], short)]
            new = rows_of(s); (L2, n2, full), (L3, n3, part) = ends[0][2], ends[1][2]; full.pop(); part.pop(); k = len(part) - 1
            if (LS[L2], n2) == (LS[L3], n3) == s[:2] and part == new[:k + 1] and full[-1] == part[-1]: return z, L2, n2, full[:-1] + new[k:], s[6], N
    z, N, s = run(rows, last)
    return (z, LS.index(s[0]), s[1], rows_of(s), s[6], N) if z == 'ok' else (z, 0, 0, [], 0, N)


def run_on(L, n1, rows, phi, limit, events):
    """follow the irregular blocks until a halt, until none is left, or for `limit` seconds"""
    start = time.time()
    while irregular(rows):
        if time.time() - start > limit: return 'time'
        I = irregular(rows); rows = rows[:I[-1] + 30]; passed = []
        what, vis, x = follow([0, L, n1], rows, 2, passed=passed); events += [('front',) + q for q in passed]
        if what == 'gone': return 'no halt'
        vis -= min(vis, 9); _, _, (L, n1, rows) = follow([0, L, n1], rows, 2, vis, []); rows.pop(); phi ^= vis % 2
        P = min(irregular(rows), key=lambda i: rows[i][1]); events.append(('between walls', P, rows[P][2]))
        z, L, n1, rows, phi, _ = exact(L, n1, rows, 1, P, lambda r, last: settle(L, n1, phi, r, last, 0 if phi else -1, Fraction(8), 60))
        if z != 'ok': return z
    return 'no halt'


def one(job):
    life, seed = job; rnd = random.Random(seed); events = []
    visit = 2 * rnd.randint(20000, 60000)
    with tempfile.TemporaryDirectory() as d:
        fn = os.path.join(d, 'list.txt')
        subprocess.run([life, '1000000', '1000000', fn, str(visit)], stdout=subprocess.DEVNULL); (_, _, _, phi, off, g), rows, last = load(fn)
    rows = rows[len(rows) - rnd.randint(300, 900):]; n1 = 1 + 4 * rnd.randint(0, 1)
    z, L, n1, rows, phi, _ = exact(1, n1, rows, last, len(rows) - 14, lambda r, last: settle(1, n1, phi, r, last, off, g, 160), 1)
    return seed, run_on(L, n1, rows, phi, 30, events) if z == 'ok' else z, events


if __name__ == '__main__':
    life, a, b, limit = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); count = collections.Counter(); start = time.time()
    with Pool(4) as pool:
        for seed, z, events in pool.imap_unordered(one, [(life, s) for s in range(a, b)]):
            count[z] += 1; print(seed, z, *events[-6:], flush=True)
            if time.time() - start > limit: pool.terminate(); break
    print(dict(count))
