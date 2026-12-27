"""A block of irregular length runs out between two walls: the exact macro on a shortened list.

    g++ -O2 -o /tmp/life c/lifetimes.cpp; /tmp/life 1000000 1000000 /tmp/at.txt 258332
    python3 py/odometer/irregular.py /tmp/at.txt 20 128 /tmp/after.txt      keep the last 20 inner blocks, follow 128 visits

The kept blocks get the same lifetimes y and remainders o as in the full list, at their new places, so they are far shorter; the first
block is the real one.  Prints the irregular blocks after every change, checks that the list model takes over again, and writes the full list
after the last visit (y as fractions) for frontlist.py."""
import sys
from fractions import Fraction
from visits import Visits, tokens, from_macro, macro

LS = ['', '10', '110']


def load(fn):
    f = [l.split() for l in open(fn).read().split('\n') if l]
    h = [int(x) for x in f[0][:5]] + [Fraction(f[0][5])]
    return h, [[int(r), Fraction(y), int(o)] for r, y, o in f[1:-1]], int(f[-1][0])


def whole(x):
    assert x.denominator == 1
    return x.numerator


if __name__ == '__main__':
    (vis, L, n1, phi, off, g), rows, last = load(sys.argv[1]); keep, N = int(sys.argv[2]), int(sys.argv[3])
    part = rows[-keep:]; scale = lambda i: Fraction(6 * 4 ** i, 4)
    m = Visits(LS[L], n1, [r for r, _, _ in part] + [last], [0] * (keep + 1), [whole(y * scale(i)) + o for i, (_, y, o) in enumerate(part)],
               whole(g * scale(keep)) + off, phi)
    res, tapes = macro(tokens(m), N)
    print(res, 'after', len(tapes), 'visits')
    if res != 'ok': sys.exit()
    states = [from_macro(t) for t in tapes]; before = None
    for i, (_, _, r, _, R, _, _) in enumerate(states):
        irr = [(len(R) - j, x % 6) for j, x in enumerate(R) if x % 6]
        if [o for _, o in irr] != before: print('visit', vis + i + 1, 'irregular blocks (place from the right end, R mod 6)', irr); before = [o for _, o in irr]
    i = N - 1
    while i:
        q = Visits(*states[i - 1])
        try: q.visit()
        except Exception: break
        if q.state() != states[i]: break
        i -= 1
    print('the list model holds again from visit', vis + i + 1)
    # the blocks left of the shortened part only lose the time that has passed
    a, b, t = L, n1, 0
    for _ in range(N):
        while True:
            assert b > 4; b -= 1; t += 4
            if a == 0: a = 1; b -= 1; break
            if a == 1: b -= 1
            a = 0
    s = states[-1]; assert (LS[a], b) == s[:2] and all(y > t + 8 for _, y, _ in rows[:-keep])
    with open(sys.argv[4], 'w') as f:
        o = -1 if s[5] % 6 == 5 else s[5] % 6
        print(vis + N, a, b, s[6], o, (s[5] - o) / scale(len(s[4])), file=f)
        for r, y, o in rows[:-keep]: print(r, y - t, o, file=f)
        for i, x in enumerate(s[4]): print(s[2][i], (x - x % 6) / scale(i), x % 6, file=f)
        print(s[2][-1], file=f)
