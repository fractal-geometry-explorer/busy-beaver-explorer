"""How much of the safety margin comes from the settled part of the word?  (CLOSEDSET.md, section 9)

For round r the script takes the body of u_r (the word after its leading Vs, up to its last V) and finds the longest
prefix that comes back unchanged P rounds later, for the best P in PERIODS: the settled part.  A gain (README) is a K
or Q whose left neighbour answers B.  The gains split into those in the body, those in the final descent at heights
above the settled part, and those in the descent next to it.  The next final descent has a length of about 3 times
the number of gains, so 3 * gains / H is the factor by which the descent grows.

usage: python3 settle.py margin N [--start S]   the split for rounds 8..N, the table started in state S
       python3 settle.py factors N              how many different factors of length 6..16 the first third of the body has
"""
import re
import sys

from closedset import heights, lead, nxt
from potential import mids
from roundmap import first_round, formulas

PERIODS = (2, 4, 6, 8, 12, 16)


def words(n, start):
    u = first_round(start)[1] if start != 'A' else 'VKQ'
    out = [u]
    while len(out) <= n:
        out.append(nxt(out[-1]))
    return out


def gains(u):
    """1 for every token (the word padded with Ks) that is a gain."""
    xs, answers, _, _ = formulas(u)
    return [int(t != 'V' and left == 'B') for t, left in zip(mids(u, xs), answers[1:] + ['A'])]


def common(u, v):
    n = 0
    while n < min(len(u), len(v)) and u[n] == v[n]:
        n += 1
    return n


def margin(n, start):
    w = words(n + max(PERIODS), start)
    print('round tokens   H | settled  of body  period  heights below | gains: body, descent above, descent next to it'
          ' | 3 gains/H, settled part alone')
    for r in range(8, n + 1):
        u, a = w[r], lead(w[r])
        end = u.rindex('V') + 1
        h = heights(u)
        size, period = max(((common(u[a:end], w[r + p][lead(w[r + p]):]), p) for p in PERIODS), key=lambda z: (z[0], -z[1]))
        floor = min(h[a + size:end + 1])       # the descent below this height faces only settled tokens
        g = gains(u)
        body = sum(g[:end])
        next_to = sum(x for i, x in enumerate(g[end:]) if 0 < h[end] - i <= floor)
        above = sum(g) - body - next_to
        print(f'{r:5} {len(u):6} {h[end]:4} | {size:6} {end - a:8} {period:6} {floor:8} | {body:6} {above:6} {next_to:6}'
              f' | {3 * sum(g) / h[end]:.2f} {3 * next_to / floor:.2f}')


def factors(n):
    seen = {k: set() for k in (6, 8, 10, 12, 16)}
    print('round, longest run of Vs in the first third of the body, different factors of length', *seen, '(so far)')
    for r, u in enumerate(words(n, 'A')):
        if r < 16:
            continue
        body = u[lead(u) + 60:u.rindex('V') + 1]
        body = body[:len(body) // 3]
        for k in seen:
            seen[k] |= {body[i:i + k] for i in range(len(body) - k + 1)}
        print(r, max(map(len, re.findall('V+', body))), *(len(s) for s in seen.values()))


if __name__ == '__main__':
    args = sys.argv[1:]
    start = args[args.index('--start') + 1] if '--start' in args else 'A'
    if args[:1] == ['margin']:
        margin(int(args[1]), start)
    elif args[:1] == ['factors']:
        factors(int(args[1]))
    else:
        sys.exit(__doc__)
