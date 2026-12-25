"""walk_rule.py : which rows bring two walls together (lean/Settled.lean), tested on the map of queue_map.py.

    python3 walk_rule.py            about 45 seconds

A row of tokens with no wall in it is settled.  On such a row the left end is a walk: with the number j and the next token z it goes to
j + z - 1 and sends j walls at once, or skips a token if j = z = 0.  Each wall runs over the places behind z in pairs and takes 1 from the
first token of a pair to the second, if the first is not 0.  So two walls leave together exactly when j > 1.
1. Random settled rows: numbers and tokens of the walk, as far as no wall meets 0 0 0 at the start of a pair.
2. The same for the tokens in front of the first wall, in rows from both runs from blank tape.
3. Two walls together at the right end write 3 1 0 0 0.
4. The number 3 in front of 1 0 0 0 0 stays 3 while tokens 1 follow.
"""
import random
import sys

from queue_map import STARTS, move
from right_end import pieces, text, trip
from trip_rules import U, token

SKIP = 'skip'


def run_over(row):
    """what a wall leaves of a row, as far as this is known"""
    out = []
    while len(row) > 2 and row[:3] != [0, 0, 0]:
        out += [row[0] - 1, row[1] + 1] if row[0] else row[:2]
        row = row[2:]
    return out


def walk(j, row):
    """the steps (number, token) of the left end on a settled row"""
    steps = []
    while row:
        z, row = row[0], row[1:]
        if j is None:
            steps.append((SKIP, z))
            j = z
            continue
        steps.append((j, z))
        for _ in range(j):
            row = run_over(row)
        j = z + j - 1 if z + j else None
    return steps


def on_the_map(j, row, n):
    """the same from the map; one step of the walk is up to three moves"""
    steps = []
    while len(steps) < n:
        z = pieces(text(trip(row)))[0]
        steps.append((SKIP if j is None else j, z))
        together = j is not None and z + j > 0
        j, row = move(j, row)
        if together:                    # 0 in front of 0 x ..., then `none`, then x
            _, row = move(j, row)
            j, row = move(None, row)
    return steps


def test(rows):
    """rows with a number and a settled part: steps compared, steps with two walls or more, wrong rows"""
    compared = more = wrong = 0
    for j, settled, row in rows:
        steps = walk(j, settled)
        compared += len(steps)
        more += sum(a != SKIP and a > 1 for a, _ in steps)
        wrong += on_the_map(j, row, len(steps)) != steps
    return f'{compared} steps, {more} with two walls or more together, {wrong} rows wrong', not wrong


def random_rows(n):
    pick = random.Random(6)
    for _ in range(n):
        row = [pick.choice([0, 1, 1, 1, 1, 2, 2, 3]) for _ in range(pick.randint(10, 60))]
        yield 0, row, row + [1, 1, 1, 0]


def rows_of_run(name, moves, every):
    j, row, _, _ = STARTS[name]
    for i in range(moves):
        if i % every == 0:
            first = next((k for k, x in enumerate(row) if not token(x)), len(row) - 1)
            if first > 5:
                yield j, row[:first], row
        j, row = move(j, row)


def visits(row, n):
    for _ in range(n):
        row = pieces(text(trip(row)))
    return row


def main():
    sys.setrecursionlimit(20000)
    lines = [('random settled rows', *test(random_rows(400)))]
    for name in STARTS:
        lines.append((name, *test(rows_of_run(name, 800, 10))))
    good = all(visits([U, U, x, y] + [1] * (k + 1) + [0], k + 8) == [x, y + 2] + [0, 2] * (k + 2) + [3, 1, 0, 0, 0, 1, 0]
               for x in range(4) for y in range(4) for k in range(12))
    lines.append(('two walls at the right end', '3 1 0 0 0 in 192 cases' if good else 'WRONG', good))
    j, row = 3, [1, 0, 0, 0, 0] + [1] * 60 + [0]
    numbers = {a for a, _ in on_the_map(j, row, 60)}
    lines.append(('3 in front of 1 0 0 0 0', f'numbers in 60 steps: {sorted(numbers, key=str)}', numbers == {3}))
    for name, line, _ in lines:
        print(f'{name}: {line}')
    sys.exit(not all(ok for _, _, ok in lines))


if __name__ == '__main__':
    main()
