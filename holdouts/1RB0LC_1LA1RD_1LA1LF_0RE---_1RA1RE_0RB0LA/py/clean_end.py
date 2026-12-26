"""clean_end.py : the rule of lean/CleanEnd.lean for a clean right end, compared with the machine

    python3 clean_end.py            about 30 seconds

A clean tape is a list of tokens and a number c that says how busy the right end is.  The rule gives the next number of the left end and the next list as long as
the left end is simple: the number is 0, or it is 1 and a wall may be sent now (an odd number of tokens after the one before).
From rows of tokens picked at random the numbers must be the same as those of the map of queue_map.py, step by step; the list must have no three tokens 0
in line with the next wall.
"""
import random
from collections import Counter

from queue_map import move

MADE = [[1], [1], [0]]
ROWS, STEPS = 300, 400


def visit(tokens, busy):
    return tokens + (MADE[busy] if busy < 3 else []), max(busy - 1, 0)


def send(tokens, busy):
    """what one more wall leaves"""
    left, pairs = [], 0
    while tokens:
        (x, y, *tokens), busy = visit(tokens, busy)
        assert x or y or tokens[0], 'a bad meeting'
        left += [x - 1, y + 1] if x else [0, y]
        pairs += 1
    assert busy == 0, 'the right end is busy'
    return left + [0, 0], pairs + 3


def in_order(tokens, may_send):
    line = tokens[1:] if may_send else tokens
    return all(any(line[i:i + 3]) for i in range(0, len(line) - 2, 2))


def step(number, tokens, busy, may_send):
    """one step of the left end (step_clean): the number, the tokens and the right end after it, may a wall be sent then, and the walls sent"""
    (first, *tokens), busy = visit(tokens, busy)
    if number + first == 0:
        (number, *tokens), busy = visit(tokens, busy)
        return number, tokens, busy, may_send, 0
    if number:
        tokens, busy = send(tokens, busy)
    return number + first - 1, *visit(*visit(tokens, busy)), number == 1 or not may_send, number


def main():
    pick, count = random.Random(1), Counter()
    for _ in range(ROWS):
        tokens, may_send = [pick.choice((0, 0, 1, 1, 1, 2)) for _ in range(pick.randint(0, 60))], pick.random() < .5
        if not in_order(tokens + [1], may_send):
            count['rows not in order, left out'] += 1
            continue
        count['rows'] += 1
        number, busy, state, row = 0, 0, 0, tokens + [0]
        for _ in range(STEPS):
            if number > 1 or number and not may_send:
                count['ended with two walls or more' if number > 1 else 'ended with a wall in the other line'] += 1
                break
            moves = 3 if number + visit(tokens, busy)[0][0] else 2
            number, tokens, busy, may_send, walls = step(number, tokens, busy, may_send)
            assert in_order(tokens, may_send), 'three tokens 0 in line'
            for _ in range(moves):
                state, row = move(state, row)
            assert state == number, 'the machine has another number'
            count['steps'] += 1
            count['walls'] += walls
        else:
            count[f'still clean after {STEPS} steps'] += 1
    for name, often in count.items():
        print(f'{name}: {often:,}')
    print('the machine has the same number after every step')


if __name__ == '__main__':
    main()
