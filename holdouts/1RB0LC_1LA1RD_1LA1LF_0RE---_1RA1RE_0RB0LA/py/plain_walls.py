"""plain_walls.py : when three walls, an even rest and two walls next to each other leave a long token alone (see two_walls.py)

    python3 plain_walls.py             about a minute: 1,200,000 tokens of the run of state B
    python3 plain_walls.py 78000000    so many tokens of that run: about 20 minutes

PLAIN is the way the three groups of the bunch SHORT come to the right end when nothing is left of the walls before them: a single wall and the end at rest,
the same once more, a single wall that comes too early for the end to be at rest.
1. Test tapes with tokens picked at random, then SHORT, an even rest g, TWO, a rest of 19, TWO: how SHORT comes to the right end, and is there a ladder?
2. The run of state B: each place where TWO comes after SHORT and an even rest, and how that SHORT comes to the right end.
"""
import os
import random
import sys
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor

from ladders import steps
from row_source import TWO, bunches, lines
from token_run import build
from two_walls import SHORT

PLAIN = '010110 0 1 0101 | 010110 0 1 0101 | 010110 1 0 0101001'
TAPES, REST = 600, 19


def arrivals(program, start, tokens):
    """token at which the walls were sent: the walls, the tokens behind them, the end"""
    return {int(line.split(' ', 1)[0]): line.split(' ', 4)[4] for line in lines(program, start, tokens, 'sent')}


def way(sent, start):
    """how the bunch SHORT that starts at this token comes to the right end"""
    return ' | '.join(sent[x] for x in range(start, start + 6) if x in sent) or 'nothing comes by itself'


def test_tape(program, name, number):
    pick = random.Random(number)
    row = [1] * 20 + [pick.choice((0, 0, 1, 1, 1, 2, 3)) for _ in range(pick.randint(2, 12))] + [1] * pick.randint(2, 40) + [0, 1] * 2
    row += [1] * pick.randint(60, 90) + [2] + [1] * (REST + 2) + [2] + [1] * 20
    with open(name, 'w') as f:
        f.write(' '.join(map(str, row + [1] * 300)))
    tokens = 9 * (len(row) + 300)
    found = steps(program, name, tokens)
    made = bunches(found)
    for i in range(1, len(made) - 2):
        if [bunch for _, _, bunch in made[i:i + 3]] == [SHORT, TWO, TWO] and made[i + 1][0] % 2 == 0 and made[i + 1][0] >= 50 and made[i + 2][0] == REST:
            ladder = max((often for j, z, often in found if (j, z) == (2, 1)), default=0)
            before = ' '.join(f'({rest}) {bunch}' for rest, _, bunch in made[:i]) + f' ({made[i][0]})'
            return before, way(arrivals(program, name, tokens), made[i][1]), ladder


def main():
    tokens = int(sys.argv[1]) if len(sys.argv) > 1 else 1200000
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(4) as pool:
        program = build('token_run', folder)
        tests = [t for t in pool.map(lambda i: test_tape(program, os.path.join(folder, f't{i}'), i), range(TAPES)) if t]
        table, seen = defaultdict(Counter), set()
        for before, how, ladder in tests:
            if before not in seen:
                seen.add(before)
                table[how][ladder if ladder > 30 else 'none'] += 1
        print(f'{TAPES} test tapes, {len(tests)} with the bunches wanted, {len(seen)} different beginnings; how SHORT comes to the right end: ladder, how often')
        ways = sorted(table, key=lambda how: (how != PLAIN, -sum(table[how].values())))
        for how in ways[:7]:
            print('  PLAIN' if how == PLAIN else f'  {how}', dict(sorted(table[how].items(), key=str)))
        rest = [often for how in ways[1:] for ladder, often in table[how].items() if ladder != 'none']
        print(f'  all {len(ways) - 1} other ways: {sum(sum(table[how].values()) for how in ways[1:])} beginnings, {sum(rest)} with a ladder')
        left, sent = pool.submit(steps, program, 'B', tokens), pool.submit(arrivals, program, 'B', tokens)
        rows, sent = bunches(left.result()), sent.result()
    print(f'run of state B, {tokens:,} tokens')
    for i in range(1, len(rows) - 1):
        rest, start, bunch = rows[i]
        if bunch == TWO and rows[i - 1][2] == SHORT and rest % 2 == 0 and start < max(sent):
            how = way(sent, rows[i - 1][1])
            print(f'  TWO at token {start:,}, g = {rest}, n = {rows[i + 1][0]}:', 'PLAIN' if how == PLAIN else how)


if __name__ == '__main__':
    main()
