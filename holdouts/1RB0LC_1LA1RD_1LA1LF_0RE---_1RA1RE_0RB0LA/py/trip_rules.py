"""trip_rules.py : what one visit of the head does to any row of tokens and walls (partly proved in lean/Touching.lean).

    python3 trip_rules.py               about 1 minute; the runs up to arrival 20000 at the left end
    python3 trip_rules.py FIRST LAST    arrivals FIRST to LAST; 1 171000 takes about 30 minutes

A tape is a list of pieces.  A token t_(3j+2) is the number j; the walls are, with w the second entry,
    U = 010110,  N w = 0100 (10)^(3w),  G w = 01011010 (10)^(3w),  H = 010110110,  J w = 010110 (01)^(3w) 0.
`trip` is one visit, `front` what a tape right behind a wall N w makes of itself in that visit.  They were found by experiment.
1. The rules on random rows, against the machine; the rows where they do not apply are counted.
2. The rules on the whole tape at each arrival in the runs of X(0, M, b), b = 41 and 66 (c/trip.cpp, the same rules); not compared
   are the first 16 pieces and the last token, on which the two ends act.
"""
import os
import random
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from meeting_words import visit
from round_rule import HERE

U, H, N0 = ('U', 0), ('H', 0), ('N', 0)
START = {'U': '010110', 'H': '010110110', 'N': '0100', 'G': '01011010', 'J': '010110'}
PIECES = [0] * 5 + [1, 1, 2, 3, U, U, N0, N0, ('N', 1), ('N', 2), ('G', 0), ('G', 1), H, ('J', 0), ('J', 1)]


class Unknown(Exception):
    """the rules do not apply; the reason"""


def token(x):
    return isinstance(x, int)


def cells(row):
    text = ''
    for x in row:
        if token(x):
            text += '01' * (3 * x + 2) + '0'
        else:
            text += START[x[0]] + {'N': '10', 'G': '10', 'J': '01'}.get(x[0], '') * (3 * x[1]) + '0' * (x[0] == 'J')
    return [int(c) for c in text]


def takes(row):
    """does a wall in front of the row take from a token at once?"""
    for x in row:
        if x != U:
            return x > 0 if token(x) else x[0] == 'J' and x[1] > 0
    raise Unknown('right end')


def take(row):
    i = next(i for i, x in enumerate(row) if x != U)
    x = row[i]
    return row[:i] + [x - 1 if token(x) else ('J', x[1] - 1)] + row[i + 1:]


def crashes(row):
    """does the row start, behind walls U, with an empty token that meets a crash?"""
    i = next((i for i, x in enumerate(row) if x != U), None)
    if i is None:
        raise Unknown('right end')
    return row[i] == N0 and not takes(row[i + 1:]) and not crashes(row[i + 1:])


def two_tokens(row, first=None):
    if len(row) < 2:
        raise Unknown('right end')
    if not (token(row[0]) and token(row[1])) or first not in (None, row[0]):
        raise Unknown('a crash into G, H or J')
    return row[0], row[1], row[2:]


def crash(row):
    """the wall a crash starts with, from what the visit makes of the tape behind the empty tokens"""
    if not row:
        raise Unknown('right end')
    x = row[0]
    if token(x):
        return [('G', x)] + row[1:]
    if x[0] not in 'UN':
        raise Unknown('a crash into G, H or J')
    return [H if x == U else ('J', x[1])] + row[1:]


def trip(row):
    """the row after one visit"""
    if not row:
        return []
    x, rest = row[0], row[1:]
    if token(x):
        return [x] + trip(rest)
    kind, w = x
    if kind == 'H':
        return [0, 0, 0] + rest
    if kind == 'G':
        return [0, 0, ('N', w)] + rest
    if kind == 'J':
        return [w, 0] + crash(rest)
    if kind == 'N':
        if w or takes(rest) or crashes(rest):
            return [0, w] + front(rest)
        _, b, row = two_tokens(trip(rest), 0)
        row = crash(row)
        for _ in range(b):
            row = front(row)
        return [b + 1] + row
    if rest and rest[0] == N0 and crashes(rest):
        _, b, row = two_tokens(trip(rest[1:]), 0)
        return [1, 0, ('N', b)] + row
    a, b, row = two_tokens(trip(rest))
    return [a, b + 1] + front(row)


def front(row):
    if takes(row):
        return [U] + take(row)
    if row[0] == U and crashes(row):
        return [U] + front(row[1:])
    if row[0] == N0:
        row = front(row[1:])
        return [('G', row[0][1])] + row[1:] if row[0][0] == 'N' else [N0] + row
    _, b, row = two_tokens(trip(row), 0)
    return [('N', b)] + row


def test(row):
    try:
        want = trip(row)
    except Unknown as reason:
        return f'not covered, {reason}'
    got = visit(cells(row))
    return 'right' if got and got[0] == cells(want) else 'wrong'


def main():
    first, last = sys.argv[1:3] if len(sys.argv) > 2 else ('1', '20000')
    random.seed(1)
    got = Counter(test([random.choice(PIECES) for _ in range(random.randint(1, 6))] +
                       [random.choice((0, 1, 2)) for _ in range(random.randint(3, 9))]) for _ in range(30000))
    print('1. random rows:', ', '.join(f'{k}: {n}' for k, n in got.most_common()))
    assert not got['wrong']
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(2) as pool:
        exe = os.path.join(directory, 'trip')
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, os.path.join(HERE, '..', 'c', 'trip.cpp')], check=True)
        runs = pool.map(lambda b: subprocess.run([exe, b, first, last], check=True, capture_output=True, text=True).stdout,
                        ('41', '66'))
        for b, out in zip((41, 66), runs):
            print(f'2. b = {b}, arrivals {first} to {last}: {out.strip()}')
            assert ', wrong 0;' in out


if __name__ == '__main__':
    main()
