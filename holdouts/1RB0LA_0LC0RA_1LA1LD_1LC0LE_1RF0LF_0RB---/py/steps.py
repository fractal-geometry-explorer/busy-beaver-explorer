"""The halting step: the steps of the right part, and a comparison of the whole count with the raw machine.

    python3 steps.py w0.txt      (w0.txt: the output of `cascade word 2156`)

The run splits into the steps at the start cell and right of it (`right`) and the steps left of it (`left`, by the rules of
the cascade; for the full word `cascade exact` counts them).  `raw` runs the machine itself.
"""
import sys

T = {'A': [(1, 1, 'B'), (0, -1, 'A')], 'B': [(0, -1, 'C'), (0, 1, 'A')], 'C': [(1, -1, 'A'), (1, -1, 'D')],
     'D': [(1, -1, 'C'), (0, -1, 'E')], 'E': [(1, 1, 'F'), (0, -1, 'F')], 'F': [(0, 1, 'B'), None]}
BACK = {'A': 'B', 'C': 'A', 'D': 'B', 'F': 'B', 'E': 'F', 'e': 'B'}    # the state in which a visit comes back
EXACT_LEFT = 47162564222852677589                                      # printed by `cascade exact`


def right(word):
    """Steps of the right part until the last letter of `word` leaves it."""
    tape, pos, state, steps, n = [0] * 3000, 0, 'A', 0, 0
    while True:
        tape[pos], d, state = T[state][tape[pos]]
        pos += d
        steps += 1
        if pos < 0:
            assert word[n].upper() == state
            n += 1
            if n == len(word):
                return steps
            state, pos = BACK[word[n - 1]], 0


def left(word):
    """Steps left of the start until every letter of `word` has come back, cell by cell."""
    cells, steps = [0], 0
    for x in word:
        stack = [(0, x.upper())]
        while stack:
            i, x = stack.pop()
            while len(cells) < i + 2:
                cells.append(0)
            if not cells[i]:
                out = {'C': 'A', 'D': 'CAC'}.get(x, '')
                if x in 'ADE':
                    cells[i] = 1
            elif x == 'D':
                out = 'EC' if cells[i + 1] else 'E'
                cells[i] = cells[i + 1]
            else:
                out = {'A': 'AC', 'C': 'D', 'E': 'FC'}[x]
                if x == 'C':
                    cells[i] = 0
            steps += 1 + len(out)
            stack += [(i + 1, y) for y in reversed(out)]
    return steps


def raw(n):
    """Steps of the machine until it leaves the start cell to the left for the n-th time."""
    start = 100000
    tape, pos, state, steps = [0] * (start + 3000), start, 'A', 0
    while n:
        old = pos
        tape[pos], d, state = T[state][tape[pos]]
        pos += d
        steps += 1
        n -= old == start and d < 0
    return steps


word = [t[0] for t in open(sys.argv[1]).read().split()]
for m in (50, 200, 261):
    a, b = right(word[:m]) + left(word[:m - 1]), raw(m)
    print(f'letter {m} leaves at step {a}; the raw machine: {b}')
    assert a == b
r = right(word)
print(f'steps of the right part: {r}; halting step: {r + EXACT_LEFT:,}')
