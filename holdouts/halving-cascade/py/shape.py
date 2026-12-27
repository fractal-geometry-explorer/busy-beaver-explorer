"""The shape 0000 101 000 beside a new pair 00 1 00 (README, section 13).
python3 holdouts/halving-cascade/py/shape.py          random rows that keep the rule, left of the shape: does the fourth head come?
python3 holdouts/halving-cascade/py/shape.py LOG...   what stands next to the pairs in logs of `meetrun ... log` (see py/rule.py), and what
                                                      became of them"""
import collections
import random
import sys

T = {('b', 0): (1, 1, 'c'), ('b', 1): (0, 1, 'b'), ('c', 1): (0, 1, 'a'), ('a', 0): (1, 1, 'b'), ('a', 1): (0, -1, 'f'),
     ('f', 0): (1, -1, 'a'), ('f', 1): (1, -1, 'f')}


def fate(row):
    """row: (ground in front, colour, length), nearest first; the pair has just been made and the head leaves it to the left"""
    w, v = [], 0
    for g, colour, n in row:
        for _ in range(g):
            w.append(v)
            v ^= 1
        assert v == colour
        w += [v] * n
        v ^= 1
    t, h, s = w[::-1] + [0, 0, 1, 0, 0] + [1, 0] * 20, len(w) - 1, 'f'
    end = h + 6
    while True:
        if h < 0:
            return 'the head left the row'
        if h >= end + 4:
            return 'safe'
        if (s, t[h]) == ('c', 0):
            if t[h + 1] == 0:
                return 'halt'
            t[h], d, s = 1, -1, 'f'
        else:
            t[h], d, s = T[s, t[h]]
        h += d


def try_rows(tapes=4000, more=14):
    rng, c = random.Random(5), collections.Counter()
    for _ in range(tapes):
        row, right = [(20, 0, 3), (11, 0, 4)], 0
        while len(row) < more + 2:
            g, n = rng.randrange(4), rng.choice((2, 4))
            colour = 1 ^ right ^ (g & 1)
            if n == 4 and (colour or g != (2 if right else 3)):
                continue
            row.append((g + 12, colour, n))
            right = colour
        c[fate(row)] += 1
    print(dict(c))


def beside(files):
    sys.argv = sys.argv[:1]
    from rule import defects
    c, last = collections.defaultdict(lambda: [0] * 5), None
    for f in files:
        for line in open(f):
            a = line.split() or ['']
            if a[0] == 'B':
                row = defects(a[1], a[4:])[:2]
                last = c[' '.join('%s ground %d' % (x[1] * x[2], x[0] % 4) for x in row) if row and row[0][2] == 3 else 'anything else']
                last[0] += 1
                heads = 0
            elif a[0] in ('1', '2', '3') and last and int(a[0]) == heads + 1:
                heads += 1
                last[heads] += 1
            elif a[0] == 'tape' and last:
                last[4] += 1
    print('nearest defects: pairs, those that turned a first, second and third head, halts')
    for k, v in sorted(c.items(), key=lambda x: -x[1][0]):
        print(' ', k, v)


if __name__ == '__main__':
    beside(sys.argv[1:]) if len(sys.argv) > 1 else try_rows()
