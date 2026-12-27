"""1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC: the tape as a list of numbers, and which lists the head passes unchanged.

Right of the head a number k is the cells (110)^k 1010.  A list is settled if it splits into groups: one number k >= 5
with k % 4 = 1, or a number k >= 4 with k % 4 = 0, some numbers with k % 4 = 2, and one with k % 4 = 3.
lean/Trail.lean proves that both passes keep a settled list and move it 14 cells right.  This script

    python3 settled.py          1. puts 60 random settled lists, and 60 lists spoiled at one number, into the tape of
                                   the run at step 2,917,592 and follows the machine over them and back
                                2. reads the list right of the zone in the run (first 5*10^6 steps) each time a pass
                                   turns right again far left of the trail, and counts the numbers up to the last one
                                   that is not settled
"""
import random
import re
from collections import Counter, defaultdict
from trail import T

NINES = '1101101101101101101101101101010' * 2


def cells(numbers):
    return ''.join('110' * k + '1010' for k in numbers)


def settled(numbers):
    inside = False
    for k in numbers:
        r = k % 4
        if inside:
            if r not in (2, 3):
                return False
            inside = r == 2
        elif r == 1 and k >= 5:
            pass
        elif r == 0 and k >= 4:
            inside = True
        else:
            return False
    return not inside


def place():
    """The run, stopped in state C before two 9s of the trail, on a pass to the right."""
    t, p, q = defaultdict(int), 0, 'A'
    for n in range(3 * 10 ** 6):
        w, d, q = T[q, t[p]]
        t[p] = w
        p += d
        if n == 2917592:
            assert q == 'C' and ''.join(str(t[k]) for k in range(p, p + 62)) == NINES
            return t, p


def passes(tape, p, numbers):
    """Put the numbers before the head; does the head pass them, come back and leave them 14 cells further right?"""
    s = cells(numbers)
    t = defaultdict(int, {k if k < p else k + len(s): v for k, v in tape.items() if v})
    for i, c in enumerate(s):
        t[p + i] = int(c)
    x, q, far = p, 'C', False
    while x >= p - 60:
        w, d, q = T[q, t[x]]
        t[x] = w
        x += d
        far |= x > p + len(s) + 62
    return far and ''.join(str(t[k]) for k in range(p + 14, p + 14 + len(s))) == s


def sample(rng, m):
    out, inside = [], False
    while len(out) < m or inside:
        r = rng.choice((2, 3) if inside else (1, 4))
        out.append(r + 4 * rng.randint(r == 1, 4))
        inside = r in (2, 4)
    return out


def right_lists(steps, back=60):
    """The numbers right of the head at each turn to the right after a pass over at least 400 cells."""
    t, p, q, far, way, start = defaultdict(int), 0, 'A', 0, 1, 0
    hi = 0
    for _ in range(steps):
        w, d, q = T[q, t[p]]
        t[p] = w
        p += d
        hi = max(hi, p)
        if way * (p - far) > 0:
            far = p
        elif way * (far - p) > back:
            if way < 0 and start - far > 400:
                s = ''.join(str(t[k]) for k in range(p, hi + 1))
                m = re.search(r'1010((?:110)+1010)+', s)
                yield [len(x) // 3 for x in re.findall(r'((?:110)+)1010', m.group(0))]
            start, far, way = far, p, -way


if __name__ == '__main__':
    rng = random.Random(1)
    tape, p = place()
    good = [sample(rng, rng.randint(1, 12)) for _ in range(60)]
    assert all(map(settled, good))
    print('settled lists that pass:', sum(passes(tape, p, g) for g in good), 'of', len(good))
    bad = []
    while len(bad) < 60:
        g = sample(rng, rng.randint(2, 8))
        g[rng.randrange(len(g))] += rng.choice((-1, 1, 2))
        if min(g) > 0 and not settled(g):
            bad.append(g)
    ok = [g for g in bad if passes(tape, p, g)]
    print('spoiled lists that pass:', len(ok), 'of', len(bad), ok)
    seen = Counter()
    for a in right_lists(5 * 10 ** 6):
        a = a[:-2]                                           # the last two numbers belong to the right end
        cut = next((i for i in range(len(a) + 1) if settled(a[i:])))
        seen[cut] += 1
        n = len(a)
    print('numbers before the settled part: number of turns', sorted(seen.items()), '; last list has', n, 'numbers')
