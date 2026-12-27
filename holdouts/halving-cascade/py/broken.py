"""What breaks the rule for the ground right of a 0000 (README, sections 12 and 13)?  Random dense tapes with many touching defects, on single cells.
usage: python3 holdouts/halving-cascade/py/broken.py
For each 0000 left of the head: did a 000 next to it vanish, or is it what is left of a longer run of 0s?  Each broken place counts once."""
import collections
import random
from multiprocessing import Pool

from shape import T


def tapes(seed, n=2500):
    rng, c = random.Random(seed), collections.Counter()
    for _ in range(n):
        t, v = [], rng.randrange(2)
        for i in range(11):
            g = 24 if i == 0 else 30 if i == 10 else rng.randrange(10)
            for _ in range(g):
                t.append(v)
                v ^= 1
            if i < 10:
                t += [v] * (rng.choice((2, 4, 3, 5)) if v else 2)
                v ^= 1
        why, done, on = {}, set(), True
        while on and len(done) < 25:
            h, before = 0, None
            s = {(1, 0): 'a', (1, 1): 'b', (0, 0): 'b', (0, 1): 'c'}[rng.randrange(2), t[0]]
            while h >= 0 and on:
                k = (s, t[h])
                if k == ('a', 0) and before == ('f', 0):      # the head turns at a run of 0s: cells a to h + 1
                    a = h
                    while a > 0 and t[a - 1] == 0:
                        a -= 1
                    j = a - 1                                 # the next defect to the left: cells q to j
                    while j > 0 and t[j - 1] != t[j]:
                        j -= 1
                    q = j
                    while q > 0 and t[q - 1] == t[j]:
                        q -= 1
                    n0 = h - a + 2
                    if n0 == 3 and t[j] == 0 and j - q == 3:
                        why[q] = 'a 000 vanished'
                    why.pop(a, None)
                    if n0 >= 6:
                        why[a] = 'left of a run of six or more'
                if k == ('a', 1):                             # the head turns at a 1: look at the row left of it
                    j, last, ground = 0, None, 0
                    while j < h:
                        q = j
                        while q + 1 < h and t[q + 1] == t[j]:
                            q += 1
                        if q > j:
                            if last is not None and h - q >= 6:
                                if ground % 4 == (2 if t[j] else 3):
                                    c['rule kept'] += 1
                                elif last not in done:
                                    done.add(last)
                                    c['broken: ' + why.get(last, 'unknown')] += 1
                            last, ground = j if q - j == 3 and t[j] == 0 else None, 0
                        else:
                            ground += 1
                        j = q + 1
                before = k
                if k == ('c', 0):
                    on = t[h + 1] == 1
                    w, d, s = 1, -1, 'f'
                else:
                    w, d, s = T[k]
                t[h] = w
                h += d
                on = on and h < len(t) - 8
            if h < 0:
                why['heads'] = why.get('heads', 0) + 1
                on = on and why['heads'] < 25
    return c


if __name__ == '__main__':
    total = collections.Counter()
    with Pool(4) as pool:
        for c in pool.map(tapes, range(10, 18)):
            total += c
    print(dict(total))
