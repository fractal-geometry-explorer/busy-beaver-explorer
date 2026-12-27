"""queue_map.py : the whole machine as a map on a number and a row of tokens and walls (lean/QueueMap.lean).

    python3 queue_map.py            about 15 seconds

Whenever the head is about to visit the row, the tape to its left is `1 (011111)^j 011` for a number j, or `11 011` (here None).
One visit turns the row into a token z and a rest Z.  Then
    None  becomes z, with the row Z;
    j     sends its j walls over Z, which gives V (`front`, j times); z + j = 0 becomes None with V, z + j = x + 1 becomes 0
          with the tokens 0, x and V.
Rows are written as in trip_rules.py, visits are done by right_end.py.

1. The machine from blank tape in state A stands after 288 steps at (0; 0 1 0), in state B after 95 steps at (0; 0 0).
2. From both rows, and from the rows after the steady regime (66 and 41 tokens 1), every move of the map is compared with the
   machine: from the tape before the move the machine must reach the whole tape after it.
"""
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from meeting_words import STEP
from right_end import front, pieces, text, trip
from trip_rules import token

sys.setrecursionlimit(20000)       # the rules go through a row by recursion
STARTS = {'A from blank tape': (0, [0, 1, 0], 288, 0), 'B from blank tape': (0, [0, 0], 95, 1)}
STEADY = '10111110111110101010101010111011'        # left of the row where the steady regime ends
MOVES = 1000


def left_cells(j):
    return '11011' if j is None else '1' + '011111' * j + '011'


def move(j, row):
    row = pieces(text(trip(row)))
    z, rest = row[0], row[1:]
    assert token(z)
    if j is None:
        return z, rest
    for _ in range(j):
        rest = pieces(text(front(rest)))
    return (0, [0, z + j - 1] + rest) if z + j else (None, rest)


class Machine:
    """a tape that is blank outside the given cells, and the head on the first cell of `right`"""

    def __init__(self, left='', right='', state=0):
        self.tape = [0] * 100 + [int(c) for c in left + right] + [0] * 100
        self.head, self.state, self.steps = 100 + len(left), state, 0

    def step(self):
        write, way, self.state = STEP[self.state, self.tape[self.head]]
        self.tape[self.head] = write
        self.head += way
        self.steps += 1
        if self.head < 50 or self.head > len(self.tape) - 50:
            self.tape = [0] * 100 + self.tape + [0] * 100
            self.head += 100

    def at(self, left, right):
        """the head is in state A between these cells, and the rest of the tape is blank"""
        n = len(left)
        if self.state or self.tape[self.head - n:self.head] != left or any(self.tape[self.head - n - 40:self.head - n]):
            return False
        return self.tape[self.head:self.head + len(right)] == right and 1 not in self.tape[self.head + len(right):] \
            and 1 not in self.tape[:self.head - n]

    def reaches(self, j, row, most=10 ** 6):
        """run on, at least one step, to the tape with this row; None if it does not come up"""
        left, right = [int(c) for c in left_cells(j)], [int(c) for c in text(row)]
        for _ in range(most):
            self.step()
            if self.at(left, right):
                return self.steps
        return None


def compare(job):
    name, j, row, moves = job
    machine, states, longest = Machine(left_cells(j), text(row)), Counter(), 0
    for i in range(moves):
        states[j] += 1
        j, row = move(j, row)
        if machine.reaches(j, row) is None:
            return f'{name}: move {i + 1} is WRONG', False
        longest = max(longest, len(row))
    numbers = ', '.join(f'{"none" if k is None else k}: {n}' for k, n in states.most_common(6))
    return f'{name}: {moves} moves in {machine.steps} steps, all right; {len(row)} pieces at the end; left end {numbers}', True


def after_steady(tokens):
    """the first state of the map in the run from the end of the steady regime"""
    row = [0, 0, 0, 0, 0, 0, 2, 0, 0, 0] + [1] * tokens + [0]
    machine = Machine(STEADY, text(row))
    while True:
        machine.step()
        if machine.state == 0:
            tape = ''.join(map(str, machine.tape[:machine.head])).lstrip('0')
            for j in range(12):
                if tape == left_cells(j):
                    right = pieces(''.join(map(str, machine.tape[machine.head:])).rstrip('0'))
                    if right and token(right[0]) and all(token(x) or x[0] != '?' for x in right):
                        return j, right


def main():
    ok = True
    jobs = []
    for name, (j, row, steps, state) in STARTS.items():
        machine = Machine(state=state)
        for _ in range(steps - 1):
            machine.step()
        good = machine.reaches(j, row, 1) == steps
        ok = ok and good
        print(f'{name}: after {steps} steps at {j}; {row}: {"right" if good else "WRONG"}')
        jobs.append((name, j, row, MOVES))
    for tokens in (66, 41):
        jobs.append((f'after the steady regime, {tokens} tokens', *after_steady(tokens), MOVES))
    with ProcessPoolExecutor() as pool:
        for line, good in pool.map(compare, jobs):
            ok = ok and good
            print(line, flush=True)
    sys.exit(not ok)


if __name__ == '__main__':
    main()
