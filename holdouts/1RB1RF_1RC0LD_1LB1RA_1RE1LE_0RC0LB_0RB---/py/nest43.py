"""nest43.py: the whole table 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB--- as a stack of 4/3 counters.

    python3 py/nest43.py pieces        print lean/NestPieces.lean (the turns inside a word; bbtools.symtm.prove)
    python3 py/nest43.py check [N]     the rules inside a word against the table: visits to N random words (default 5000)
    python3 py/nest43.py run [N]       the three runs by the rules alone, N stages (default 30000): does a level run out of triples?

The rules are proved in lean/Nest.lean.  Left of the head stands 1^n 0 w(L), with w([]) = blank and w(a :: L) = 1^a 0 w(L).  Right
of it stand the levels, innermost first: a level is (c, j), a junction of the form j (0: `1 1 0`, 1: `1 0`, 2: `0`) and c triples
`010`, behind which the next level starts.  The last thing is the right end of the tape, in one of seven forms.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "..", "..", "tools", "py")]
A, B, G = 0, 1, 2                               # right of the head: 1 1 0 T, 1 0 T, 0 T with T = (010)^c ...


class Empty(Exception):
    pass


def use(c):
    if c == 0:
        raise Empty
    return c - 1


def step(lv, n, L):
    """One rule on the innermost level lv[0] = (c, j); returns (n, L, r): r is not None when the outermost level is left."""
    c, j = lv[0]
    c2 = use(c) if j == G else c; j2 = (j + 1) % 3
    if n % 3 == 1:
        lv[0] = (c2, j2); return n + 1, L, None
    if n % 3 == 2:
        lv[0] = (c2, j2); lv.insert(0, (n // 3 + 1, G))
        return (L[0], L[1:], None) if L else (0, [], None)
    a, R = (L[0], L[1:]) if L else (0, [])
    if n:
        lv[0] = (c2, j2); return n - 3, [a + 4] + R, None
    if j == B:
        lv[0] = (use(c), B); return a + 4, R, None
    r, L = (2, [a + 1] + R) if j == A else (0, [2, a + 1] + R)
    if j == G:
        c = use(c)
    lv.pop(0)
    if lv:
        return 3 * c + r, L, None
    lv.append((c, None))
    return None, L, r


def visit(P, far=10 ** 7, limit=10 ** 5):
    """The visit to the word w(P): triples used, new word, 1s in front of it (as stage.visit)."""
    lv = [(far, G)]; n, L = (P[0], P[1:]) if P else (0, [])
    for k in range(limit):
        n, L, r = step(lv, n, L)
        if r is not None:
            return far - lv[0][0], L, r


def check(count, seed=1):
    import random
    import stage
    rnd = random.Random(seed); ok = 0; empty = [0, 0]
    while ok < count:
        P = [rnd.randint(0, 16) for _ in range(rnd.randrange(1, 5))]
        while P and not P[-1]:
            P.pop()
        t = stage.visit(P)
        try:
            v = visit(P)
        except Empty:
            empty[t is None] += 1; continue
        if t is None or (t[2], t[3], t[4]) != v:
            sys.exit('differs: %s %s %s' % (P, t, v))
        ok += 1
    print('%d random words agree; in %d more a level ran out of triples, and the table halts on %d of these' % (ok, sum(empty), empty[1]))


# the right end: the next form, and the number phi with S = 4n + 3 phi
NXT = {'s0': 'one', 's3': 't0', 't0': 't1', 't1': 't2', 't2': 'one', 'one': 'z1', 'z1': 'one'}
PHI = {'one': 0, 't1': 8, 't2': 8, 's0': 4, 's3': 4, 't0': 4, 'z1': 4}
LASTK = {'s3': -3, 't0': -2, 't2': 1}
STARTS = (('A', 387, 27, [1], 's3'), ('D', 20026, 167, [1], 's3'), ('C', 718109, 1034, [], 's3'))     # lean/Ladder.lean


def loop(lv, n, L):
    """The first trips of a block divisible by 3 at once: nine 1s become twelve of the next block, for one triple."""
    c, j = lv[0]; u = n // 9
    if n % 3 or j != G or not u:
        return n, L
    if c < u:
        raise Empty
    lv[0] = (c - u, G)
    return n - 9 * u, [(L[0] if L else 0) + 12 * u] + L[1:]


def run(count):
    """The three runs by the rules, from stage to stage; yields the pairs (main block, prefix)."""
    for q, at, n, L, t in STARTS:
        out = []; deep = 0; low = None
        for k in range(count):
            while n % 3:                                    # the main block, form t of the right end
                n1 = (4 * n + 3 * PHI[t] + 4 - 3 * PHI[NXT[t]]) // 4
                if n % 3 == 1:
                    if n < 4:
                        sys.exit('start %s: short main block' % q)
                    n = n1
                else:
                    c0 = n1 // 3; lv = [(c0, G)]; n, L = (L[0] if L else 0), L[1:]; r = None
                    while r is None:
                        n, L = loop(lv, n, L); n, L, r = step(lv, n, L); deep = max(deep, len(lv))
                    c = lv[0][0]; n = 3 * c + r
                    if low is None or c0 * low[1] < low[0] * (c0 - c):
                        low = (c0, c0 - c, k)
                t = NXT[t]
            if n < 12:
                sys.exit('start %s: short main block' % q)
            a, L = (L[0], L[1:]) if L else (0, [])
            t, n = ('s3' if (n // 3 + LASTK.get(t, 0)) % 2 else 's0'), (4 * n + 3 * PHI[t]) // 3 + 1 + a
            out.append((n, L))
        print('start %s: %d stages, no level runs out of triples; main block of %d bits at the end, at most %d levels inside a prefix, '
              'least triples / used %.2f (stage %d)' % (q, count, n.bit_length(), deep, low[0] / low[1], low[2]))
        yield out


PIECES = """import Rules

/-! # Pieces of the stack model: the turns inside a word

Written by `py/nest43.py pieces` (`bbtools.symtm.prove`); do not edit by hand.  Every statement holds for every `k` and all
tapes `L`, `R`.  The suffix names the junction right of the head (`J` in `Nest.lean`): `a` is `1 1 0`, `b` is `1 0`, `c` is `0`.
`iw_`, `ir_`, `iz_` are the cases 2, 1, 0 mod 3 of the 1s left of the head, `ie_` is the case of no 1s. -/

namespace H65352

open TM

set_option linter.unusedVariables false
"""


def pieces():
    from bbtools.symtm import prove
    from stage import MACHINE
    IN = {'a': '1 1 0 R', 'b': '1 0 R', 'c': '0 0 1 0 R'}; OUT = {'a': '1 0 R', 'b': '0 R', 'c': '1 1 0 R'}
    rows = []
    for j in 'abc':
        rows += [('iw_' + j, 'L 0 (111)^k 1 1 B> ' + IN[j], 'L B> 0 (010)^k+1 ' + OUT[j]),
                 ('ir_' + j, 'L 0 (111)^k 1 B> ' + IN[j], 'L 0 (111)^k 1 1 B> ' + OUT[j]),
                 ('iz_' + j, 'L 0 (111)^k+1 B> ' + IN[j], 'L 1 1 1 1 0 (111)^k B> ' + OUT[j])]
    rows += [('ie_a', 'L 0 B> 1 1 0 R', 'L 1 0 1 1 B> R'), ('ie_b', 'L 0 B> 1 0 0 1 0 R', 'L 1 1 1 1 B> 1 0 R'),
             ('ie_c', 'L 0 B> 0 0 1 0 R', 'L 1 0 1 1 0 B> R')]
    print(PIECES + '\n' + '\n'.join(prove(MACHINE, n, a, b, count_first=True, rotate=True)[0] for n, a, b in rows) + '\nend H65352')


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['pieces']:
        pieces()
    elif a[:1] == ['check']:
        check(int(a[1]) if len(a) > 1 else 5000)
    elif a[:1] == ['run']:
        list(run(int(a[1]) if len(a) > 1 else 30000))
    else:
        sys.exit(__doc__)
