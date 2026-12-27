"""The dangerous moments of the real run: when an irregular block runs out between two walls or comes to the front, and what happens.

    python3 py/odometer/dangerous.py        about two minutes

Uses the list model of the relative 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF (same table with the states renamed).  The exact macro of this
machine gives the list at visit 1,200; frontlist.py follows it to the next run-out; there the exact macro takes over, on the complete list of
blocks up to 40 places right of the irregular ones, with two different ends.  Both ends must give the same list again."""
import os, sys
from fractions import Fraction
import run
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/py/odometer'))
from visits import Visits, tokens, from_macro, macro
from frontlist import follow

LS = ['', '10', '110']; scale = lambda i: Fraction(6 * 4 ** i, 4)
big = lambda v: str(v) if v < 10 ** 24 else 'about 2^%d' % v.bit_length()


class Done(Exception):
    pass


def real_list(visit):
    """the list at a visit of the left end, from the exact macro"""
    n = 0

    def log(step, s, toks, tr):
        nonlocal n
        n += 1
        if n == visit: raise Done(list(toks))
    step, s, t = run.START
    try:
        while True: s, t, step = run.run(s, t, step, 10 ** 10 ** 6, log=log)[:3]
    except Done as e: return from_macro(e.args[0])


def rows_of(state):
    return [[state[2][i], (x - x % 6) / scale(i), x % 6] for i, x in enumerate(state[4])]


def through(L, n1, rows, phi, end, N=48):
    """the exact macro until the list model has held for 12 visits: (visits, state)"""
    k = len(rows); R = [y * scale(i) + o for i, (_, y, o) in enumerate(rows)]; assert all(x.denominator == 1 for x in R)
    m = Visits(LS[L], n1, [r for r, _, _ in rows] + [1], [0] * (k + 1), [x.numerator for x in R], int(end * scale(k)) - (not phi), phi)
    while True:
        z, tapes = macro(tokens(m), N, 45)
        if z != 'ok': return z, None
        states = [from_macro(t) for t in tapes]; held = 0
        while held < 12:
            q = Visits(*states[-2 - held])
            try: q.visit()
            except Exception: break
            if q.state() != states[-1 - held]: break
            held += 1
        if held == 12: return N, states[-1]
        N *= 2


if __name__ == '__main__':
    s = real_list(1200); rows = rows_of(s); last = s[2][-1]; head = [1200, LS.index(s[0]), s[1], s[6]]
    while True:
        print('irregular blocks (place, R mod 6)', [(i, r[2]) for i, r in enumerate(rows) if r[2]], 'of', len(rows))
        if not any(r[2] for r in rows): break
        what, vis, x = follow(head, rows, last)
        print(what, 'at visit', big(vis), {k: big(v) if isinstance(v, int) else v for k, v in x.items()}, 'first block mod 16 =', x['n1'] % 16)
        if what != 'middle': break
        _, vis, (L, n1, rows) = follow(head, rows, last, vis - 9); rows.pop(); phi = head[3] ^ (vis - head[0]) % 2
        rows = rows[:max(i for i, r in enumerate(rows) if r[2]) + 40]
        ends = [through(L, n1, rows, phi, g) for g in (8, 40)]
        if ends[0][1] is None: print(ends[0][0]); break
        after = []
        for N, t in ends:                      # drop the blocks born since, and the last three, which depend on the end
            q = rows_of(t)
            while q[-1][1] < 10 ** 6: q.pop()
            after.append((N, t[0], t[1], q[:-3]))
        assert after[0] == after[1]; N, L, n1, rows = after[0]; last = 2
        print('  no halt; the list model holds again, the same with both ends')
        head = [vis + N, LS.index(L), n1, phi ^ N % 2]
