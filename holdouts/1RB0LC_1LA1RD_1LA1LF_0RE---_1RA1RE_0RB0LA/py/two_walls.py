"""two_walls.py : a shorter bunch, an even rest and two walls next to each other: a long token that is alone (see row_source.py)

    python3 two_walls.py                    about 2 minutes: 5,000,000 tokens of the run of state A
    python3 two_walls.py B 137500000        the run of state B and so many tokens: about 40 minutes

The bunch SHORT is 0.0 1.0 0.0 2.0 1.0, three walls sent in two groups; TWO is 0.2 1.1 1.0.
1. Test tapes: something, SHORT, a rest of g, TWO, a rest of n, and one more TWO.  How long is the ladder with number 2?
2. The run: each place where TWO comes after SHORT and an even rest, and whether only a long token was left of these walls when the next group came.
   All groups with more than 4 tokens between them and the next one that were only a long token then.
"""
import os
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

from ladders import steps
from row_source import TWO, bunches, lines
from token_run import build

SHORT = '0.0 1.0 0.0 2.0 1.0'
# tokens that make the left end do so: what comes first, and the tokens for it and SHORT
FIRST = {'nothing': [1] * 20 + [0, 1] * 2, '0.2 1.1^3 1.0, rest 40': [1] * 20 + [2, 1] * 2 + [1] * 40 + [0, 1] * 2,
         '0.0 1.1 1.0, rest 12': [1] * 20 + [0] + [1] * 14 + [0, 1] * 2, '0.0 1.1 1.0, rest 6': [1] * 20 + [0] + [1] * 8 + [0, 1] * 2}


def test_tape(program, folder, first, g, n):
    row = FIRST[first] + [1] * (g + 3 + (first != 'nothing')) + [2] + [1] * (n + 2) + [2] + [1] * 20
    name = os.path.join(folder, f'{len(row)}_{g}')
    with open(name, 'w') as f:
        f.write(' '.join(map(str, row + [1] * 300)))
    found = steps(program, name, 9 * (len(row) + 300))
    made = [(rest, bunch) for rest, _, bunch in bunches(found)]
    i = [bunch for _, bunch in made].index(SHORT)
    assert made[i + 1:i + 3] == [(g, TWO), (n, TWO)], (first, g, n, made[:4])
    return max((often for j, z, often in found if (j, z) == (2, 1)), default=0)


def main():
    state, tokens = (sys.argv[1], int(sys.argv[2])) if len(sys.argv) > 2 else ('A', 5000000)
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(2) as pool:
        program = build('token_run', folder)
        rests = 7, 19, 39, 79, 159
        for first in FIRST:
            print(f'test tapes, first {first}: ladder for a rest g before the two walls and n after them, n =', *rests)
            for g in (26, 46, 66, 166, 326, 27, 67, 167):
                print(f'  g = {g}:', *(test_tape(program, folder, first, g, n) for n in rests))
        left, long = pool.submit(steps, program, state, tokens), pool.submit(lines, program, state, tokens, 'long')
        rows, long = bunches(left.result()), [line.split() for line in long.result()]
    alone = {int(t[0]): int(t[1]) for t in long if int(t[1]) - int(t[0]) > 4}
    last = max(int(t[0]) for t in long)
    print(f'run of state {state}, {tokens:,} tokens; groups up to token {last:,} have come that far')
    print('only a long token, and the next group more than 4 tokens behind (sent, next one sent):', *sorted(alone.items()))
    for i in range(1, len(rows) - 1):
        rest, start, bunch = rows[i]
        if bunch == TWO and rows[i - 1][2] == SHORT and rest % 2 == 0 and start < last:
            print(f'  TWO at token {start:,}, g = {rest}, n = {rows[i + 1][0]}, before SHORT a rest of {rows[i - 1][0]} and {rows[i - 2][2][:40]}:',
                  'a long token alone' if any(start <= x <= start + 3 for x in alone) else 'no')


if __name__ == '__main__':
    main()
