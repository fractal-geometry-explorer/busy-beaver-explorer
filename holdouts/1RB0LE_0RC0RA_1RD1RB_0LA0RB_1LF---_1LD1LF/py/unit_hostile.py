"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: which incoming groups can starve the group chain (unit_groups.py)?

Only the sizes b of the groups (4, or 1 for a unit 3) steer the letters; two groups of size 1 are at least 3 apart, since
neither `aaa` nor `bb` is written.  A tape is given by the gaps between its groups of size 1.  The supply is the average d
of the groups written, twice the share of `aa` among the letters written; above 1/3 the long unit grows.

    python3 unit_hostile.py
        1. the letters written, rebuilt from the words read:  T_i = b s(W_i) a U_i  where  T_(i+1) = W_i U_i,
           s(a) = ab, s(b) = a, W_i the word that r number i reads after its R
        2. the bad tape: gaps 7 4 6 3 4 3 repeated, entered at the right moment, is written with supply below 1/3
        3. the tape written from it has supply above 0.4 again
    python3 unit_hostile.py start       prints the start state for c/unit_groups_run.c
"""
import random
import sys
from unit_supply import Reads

BAD = [7, 4, 6, 3, 4, 3]


def sizes(gaps):
    return [1] + [b for g in gaps for b in [4] * (g - 1) + [1]]


def run(gaps, rounds, marks=()):
    c = Reads(0, [(b, 0, False) for b in sizes(gaps)], None)
    at = []
    for n in range(rounds):
        if n in marks:
            at.append(len(c.out))
        c.round()
    return c, at


def rebuilt(c):
    """The letters written so far, from the words read alone, last r first."""
    s, t = {'a': 'ab', 'b': 'a'}, ''
    for w in reversed(c.word):
        r, w = w[:1] == 'R', w.lstrip('R')
        assert t.startswith(w)
        t = 'b' * r + ''.join(s[z] for z in w) + 'a' + t[len(w):]
    return t


def supply(o):
    return 2 * sum(o[i:i + 2] == 'aa' for i in range(len(o) - 1)) / len(o)


def gaps_of(o):
    at = [i for i in range(1, len(o)) if o[i - 1:i + 1] == 'aa']
    return [(q - p) // 2 for p, q in zip(at[::2], at[2::2])]


def search(tries=2000):
    """A beginning after which the bad gaps lock in the starved cycle."""
    rng = random.Random(0)
    for _ in range(tries):
        lead = [rng.randint(3, 9) for _ in range(rng.randint(2, 8))]
        c, (k,) = run(lead + BAD * 9, 200, (110,))
        if supply(''.join(c.out[k:])) < 1 / 3:
            return lead


def start():
    """The start state for c/unit_groups_run.c."""
    from unit_chain import snapshots
    from unit_groups import grouped, half
    x, g, wait = grouped(half([u for u, _ in snapshots(6000)][20], '9'))
    print(x, wait or 0, len(g), *(v for b, d, h in g for v in (b, d, int(h))))


if __name__ == '__main__':
    if sys.argv[1:] == ['start']:
        sys.exit(start())
    rng = random.Random(1)
    for _ in range(20):
        c, _ = run([rng.randint(3, 9) for _ in range(300)], 500)
        o, t = ''.join(c.out), rebuilt(c)
        assert o == 'a' + t[:-1]
    print('letters written = letters rebuilt from the words read: 20 random tapes, 500 rounds each')
    lead = search()
    print('beginning that locks:', lead)
    c, (k,) = run(lead + BAD * 90, 2300, (300,))
    o = ''.join(c.out[k:])
    print(f'gaps 7 4 6 3 4 3 repeated, rounds 300 to 2300: supply {supply(o):.4f} (needed 0.3333)')
    for g in range(3):
        gaps = gaps_of(o)
        c, (k,) = run(gaps, sum(gaps) // 2, (50,))
        o = ''.join(c.out[k:])
        print(f'the tape written from that, {len(c.word)} rounds: supply {supply(o):.4f}')
