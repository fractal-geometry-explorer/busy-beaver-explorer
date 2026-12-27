"""together.py : when several walls together pass (lean/TwoTogether.lean), compared with the machine

    python3 together.py             about 80 seconds

1. Groups of 1 to 5 walls are sent over rows of tokens picked at random, and the tokens found there afterwards are read one after the
   other.  If each pair 0 0 is followed by a token as large as the group, they must be those of the rule (up to the size of the group
   goes over in each pair).  Otherwise a wall is held up, and it is counted how often the tokens differ from the rule.
2. The same rows get a second group an odd number of tokens later.  If it is not larger than the first and the first passed, it must pass.
3. In the run of the map after the steady regime (c/together.cpp, whose first numbers are compared with queue_map.py), for every second group of
   two walls or more: is a wall of the group held up, and is the mark 0 0 0 1 among the tokens that it meets?
4. A row of tokens 1, one wall, a group of 2 to 5 walls and then single walls an odd number of tokens apart: how many of these meet a bad
   place until no more do.
"""
import os
import random
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor

from queue_map import after_steady, move
from right_end import front, pieces, text, trip
from round_rule import HERE
from trip_rules import token

ROWS, ONES = 1500, 40
STEADY_TOKENS, STEPS, CHECKED = (66, 41, 58, 73), 1000, 100
WALLS, GAPS = 24, (1, 3, 5, 7)


def read(row, count):
    """the next tokens that the head finds, and the row after them"""
    tokens = []
    for _ in range(count):
        first, *row = pieces(text(trip(row)))
        assert token(first)
        tokens.append(first)
    return tokens, row


def send(walls, row):
    for _ in range(walls):
        row = pieces(text(front(row)))
    return row


def passes(walls, tokens):
    pairs = zip(tokens[::2], tokens[1::2])
    return [z for x, y in pairs for z in (max(x - walls, 0), y + min(x, walls))]


def clear(walls, tokens):
    return all(x or y or z >= walls for x, y, z in zip(tokens[::2], tokens[1::2], tokens[2::2]))


def random_rows(seed):
    pick, count = random.Random(seed), Counter()
    for _ in range(ROWS // 4):
        length, walls = 2 * pick.randint(1, 12), pick.randint(1, 5)
        tokens = [pick.choice((0, 0, 0, 1, 2, 3, 5)) for _ in range(length)] + [5] * 6
        row = send(walls, tokens + [1] * ONES + [0])
        right = passes(walls, tokens)
        if not clear(walls, tokens):
            count['a pair 0 0 before a smaller token'] += 1
            count['... and the tokens differ from the rule'] += read(row, length)[0] != right[:length]
            continue
        assert read(row, length)[0] == right[:length], 'other tokens than the rule'
        count['groups that pass, as the rule says'] += 1
        gap, second = 2 * pick.randint(0, length // 2 - 1) + 1, pick.randint(1, walls)
        row = send(second, read(row, gap)[1])
        assert read(row, length - gap)[0] == passes(second, right[gap:] + [0])[:length - gap], 'the second group has other tokens'
        count['second groups that pass'] += 1
    return count


def numbers(number, row, count):
    """the numbers at the left end, one for each step"""
    found = []
    for _ in range(count):
        found.append(number)
        after, row = move(number, row)
        if after is not None:
            after, row = move(after, row)
        number, row = move(after, row)
    return found


def real_run(program, tokens):
    number, row = after_steady(tokens)
    out = subprocess.run([program, 'run', str(STEPS), '2'], input=f'{number} {text(row)}', capture_output=True, text=True, check=True).stdout
    first, last = out.splitlines()
    assert list(map(int, first.split()[1:CHECKED + 1])) == numbers(number, row, CHECKED), 'other numbers than queue_map.py'
    return f'{tokens} tokens after the steady regime, {STEPS} steps: {last}'


def clean(program, group, gap):
    out = subprocess.run([program, 'clean', str(group), str(WALLS), str(gap)], capture_output=True, text=True, check=True).stdout
    return group, gap, [int(line.split()[3]) for line in out.splitlines()]


def main():
    with ProcessPoolExecutor() as pool:
        total = sum(pool.map(random_rows, range(4)), Counter())
    for name, often in total.items():
        print(f'{name}: {often:,}', flush=True)
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(4) as pool:
        program = os.path.join(folder, 'together')
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', program, os.path.join(HERE, '..', 'c', 'together.cpp')], check=True)
        for line in pool.map(lambda tokens: real_run(program, tokens), STEADY_TOKENS):
            print(line, flush=True)
        print(f'single walls until the end is clean, for the four ways in which the pairs can lie ({WALLS}: not clean after so many)')
        for group, gap, walls in pool.map(lambda job: clean(program, *job), [(group, gap) for gap in GAPS for group in range(2, 6)]):
            print(f'  group of {group}, then a wall every {gap} tokens: {walls}', flush=True)


if __name__ == '__main__':
    main()
