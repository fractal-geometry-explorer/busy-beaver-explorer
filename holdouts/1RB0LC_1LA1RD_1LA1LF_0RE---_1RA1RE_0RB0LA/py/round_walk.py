"""round_walk.py : whole rounds as a walk of the left end (lean/Round.lean), compared with the map of queue_map.py.

    python3 round_walk.py            about 15 seconds

State of the walk: the number j at the left end, how many tokens are there, and these tokens; all later ones are 1.  One step takes the next
token z.  If j = z = 0 it takes a second one, which becomes the number.  Otherwise the number becomes j + z - 1, j walls are
sent, and there are j + 2 tokens more.  A wall runs in pairs over twice as many places as there are tokens and then writes 0 0 0.
1. Random rows with any number: the walk and the map take the same tokens, until a wall has a bad meeting.
2. All rows of up to 7 tokens 0, 1, 2 with the numbers 0, 1, 2: how many walks have no bad meeting in 2,000 steps.
3. The words that the row 2 1 0 leaves round after round.
"""
import itertools
import random
import re
import sys
from concurrent.futures import ProcessPoolExecutor

from walk_rule import SKIP, on_the_map


class BadMeeting(Exception):
    pass


def wall(row, there):
    """what a wall leaves of a row"""
    row = row[:2 * there] + [1] * (2 * there - len(row))
    if there == 0 or row[-1] == 0:
        raise BadMeeting
    for i in range(0, 2 * there, 2):
        if row[i]:
            row[i] -= 1
            row[i + 1] += 1
        elif row[i + 1] == 0 and row[i + 2] == 0:
            raise BadMeeting
    return row + [0, 0, 0]


def step(j, there, row):
    """number, tokens there, row; and the token taken"""
    z = row[0] if row else 1
    if j == z == 0:
        return row[1] if len(row) > 1 else 1, there, row[2:], z
    row = row[1:]
    for i in range(j):
        row = wall(row, there + i)
    return j + z - 1, there + j + 2, row, z


def compare(job):
    """how far the walk goes, and whether the map does the same"""
    j, row, most = job
    start, there, tokens, steps = j, len(row), row, []
    try:
        while len(steps) < most:
            skip = j == 0 and tokens[:1] == [0]
            number = j
            j, there, tokens, z = step(j, there, tokens)
            steps.append((number, z))
            if skip:
                steps.append((SKIP, j))
    except BadMeeting:
        pass
    return len(steps), on_the_map(start, row + [0], len(steps)) == steps


def clean(job, most=2000):
    """no bad meeting in so many steps; the largest number"""
    j, row = job
    there, top = len(row), j
    try:
        for _ in range(most):
            j, there, row, _ = step(j, there, row)
            top = max(top, j)
    except BadMeeting:
        return None
    return top


def one_round(word):
    """the word that is left when a word in a long gap has been eaten"""
    row = word + [1] * (3 * len(word) + 20)
    j, there, taken = 0, len(row), 0
    while taken < len(word) or j or row[:8] != [1] * 8:
        taken += 2 if j == 0 and row[0] == 0 else 1
        j, there, row, _ = step(j, there, row)
    return [int(c) for c in ''.join(map(str, row)).strip('1')]


def blocks(word):
    s = re.sub('1{8,}', lambda m: f' 1^{len(m[0])} ', ''.join(map(str, word)))
    return re.sub('(?:02){4,}0', lambda m: f' (02)^{len(m[0]) // 2} 0 ', s)


def main():
    pick, ok = random.Random(7), True
    with ProcessPoolExecutor() as pool:
        jobs = [(pick.randint(0, 3), [pick.choice([0, 1, 1, 1, 2, 2, 3]) for _ in range(pick.randint(1, 12))] + [1] * pick.randint(0, 40), 90)
                for _ in range(1500)] + [(0, [2, 1, 0], 250), (1, [1, 0], 250), (0, [1, 1, 1], 250)]
        found = list(pool.map(compare, jobs, chunksize=20))
        ok = all(good for _, good in found)
        print(f'{len(jobs)} rows, {sum(n for n, _ in found)} tokens taken: {sum(not good for _, good in found)} rows wrong')
        jobs = [(j, list(row)) for n in range(1, 8) for row in itertools.product((0, 1, 2), repeat=n) for j in (0, 1, 2)]
        tops = list(pool.map(clean, jobs, chunksize=50))
        print(f'{len(jobs)} short rows: {sum(t is not None for t in tops)} without a bad meeting in 2000 steps, '
              f'largest number there {max(t for t in tops if t is not None)}')
    word = [2, 1, 0]
    for r in range(5):
        print(f'round {r}: {len(word)} tokens, {blocks(word)[:230]}')
        word = one_round(word)
    sys.exit(not ok)


if __name__ == '__main__':
    main()
