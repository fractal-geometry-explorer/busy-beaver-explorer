"""clean_walls.py : which bunches of the left end let three walls come plain to the right end (see plain_walls.py)

    python3 clean_walls.py             about a minute: 2,500,000 tokens of the run of state B
    python3 clean_walls.py 78000000    so many tokens of that run: about 20 minutes

A bunch is simple if it sends only single walls, or single walls and then walls next to each other: 0.0 1.0 0.0 1.0, 0.0 1.1 1.0, 0.2 1.1^3 1.0 ...
SHORT = 0.0 1.0 0.0 2.0 1.0 and all bunches with a step 2.0, 1.2, 2.1 ... are not simple.  A bunch that starts with 0.2 is simple only after an odd rest.
1. For each SHORT: how many simple bunches come just before it, and does it come PLAIN?
2. For each bunch of the simple form, after an odd or an even rest: do all its walls come as single walls to the end at rest,
   if the bunch before it did so, or did not, or was not simple?
Both for the run and for test tapes with tokens picked at random.
"""
import os
import random
import re
import sys
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor

from ladders import steps
from plain_walls import PLAIN, arrivals, way
from row_source import bunches
from token_run import build
from two_walls import SHORT

SIMPLE = re.compile(r'(0\.0 1\.0 ?)+(0\.0 1\.1(\^\d+)? 1\.0)?|0\.0 1\.1(\^\d+)? 1\.0( 0\.0 1\.1(\^\d+)? 1\.0)*|0\.2 1\.1(\^\d+)? 1\.0')
TAPES, MANY = 300, 5


def simple(rest, bunch):
    return SIMPLE.fullmatch(bunch) is not None and rest % 2 == bunch.startswith('0.2')


def walls(bunch):
    return sum(int(step.partition('^')[2] or 1) for step in bunch.split() if not step.startswith('0.'))


def comes_alone(sent, start, after, bunch):
    """all walls of this simple bunch come as single walls to the end at rest"""
    ways = [sent[x] for x in range(start, after) if x in sent]
    return len(ways) == walls(bunch) and set(ways) == {'010110 0 1 0101'}


def count(rows, sent, three, single):
    last, before = max(sent, default=0), 0
    for i in range(1, len(rows) - 1):
        (rest, start, bunch), after = rows[i], rows[i + 1][1]
        if after > last:
            break
        if bunch == SHORT:
            three[min(before, MANY)][way(sent, start) == PLAIN] += 1
        if SIMPLE.fullmatch(bunch):
            old = rows[i - 1]
            how = 'was not simple' if not simple(old[0], old[2]) else 'came so' if comes_alone(sent, old[1], start, old[2]) else 'did not'
            single[bunch[:3], 'odd' if rest % 2 else 'even', how][comes_alone(sent, start, after, bunch)] += 1
        before = before + 1 if simple(rest, bunch) else 0


def show(three, single):
    for before, found in sorted(three.items()):
        print(f'  SHORT after {before}{" or more" if before == MANY else ""} simple bunches: PLAIN {found[True]} of {sum(found.values())}')
    for (first, rest, how), found in sorted(single.items()):
        print(f'  bunch {first} ... after an {rest} rest, the one before {how}: all single walls {found[True]} of {sum(found.values())}')


def random_tape(program, name, number):
    pick = random.Random(number)
    row = [1] * 20
    while len(row) < 400:
        row += [pick.choice((0, 0, 0, 1, 1, 1, 2)) for _ in range(pick.randint(1, 4))] + [1] * pick.randint(3, 30)
    with open(name, 'w') as f:
        f.write(' '.join(map(str, row + [1] * 400)))
    return bunches(steps(program, name, len(row))), arrivals(program, name, 4 * len(row))


def main():
    tokens = int(sys.argv[1]) if len(sys.argv) > 1 else 2500000
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(4) as pool:
        program = build('token_run', folder)
        left, sent = pool.submit(steps, program, 'B', tokens), pool.submit(arrivals, program, 'B', tokens)
        tapes = pool.map(lambda i: random_tape(program, os.path.join(folder, f't{i}'), i), range(TAPES))
        three, single = defaultdict(Counter), defaultdict(Counter)
        for rows, come in tapes:
            count(rows, come, three, single)
        print(f'{TAPES} test tapes')
        show(three, single)
        three, single = defaultdict(Counter), defaultdict(Counter)
        count(bunches(left.result()), sent.result(), three, single)
        print(f'run of state B, {tokens:,} tokens')
        show(three, single)


if __name__ == '__main__':
    main()
