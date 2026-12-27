#!/usr/bin/env python3
"""A list of gaps of the same form as the real ones from which 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB--- halts.

Reads the real and the changed list that `../c/oddgap change STAGE` prints, runs both with the token rules of tokens.py,
which are independent of the stage program, and then the changed one cell by cell.

usage: ../c/oddgap change 50 | changed_list.py
"""
import sys

from tokens import TABLE, Frame, Halt, jump, room, step, tape


def frame(line):
    """the frame at a stage start: `stage S width W n N gaps ...`"""
    words = line.split()
    gaps = []
    for w in words[7:]:
        g, _, count = w.partition("^")
        gaps += [int(g)] * int(count or 1)
    return Frame(gaps, int(words[5]), [], 2 * int(words[3]) + 2)


def halts(f):
    """does the machine halt before the digits are used up again?"""
    steps = 0
    try:
        while True:
            t = room(f)
            if t:
                steps += jump(f, t)
            if steps and not f.D and f.e % 2 == 0:
                return False, steps
            steps += step(f)[1]
    except Halt as h:
        return True, steps + h.args[0]


def cell_by_cell(f, limit):
    """steps to the halt of the plain machine from the frame, or None"""
    left, right = tape(f)
    cells = dict(enumerate(list(left) + list(right)))
    head, state = len(left), 0
    for steps in range(limit):
        act = TABLE[state, cells.get(head, 0)]
        if act is None:
            return steps
        cells[head], move, state = act
        head += move
    return None


if __name__ == "__main__":
    lists = [line for line in sys.stdin if line.startswith("stage")]
    for name, line in zip(("real list", "changed list"), lists):
        halt, steps = halts(frame(line))
        print(f"{name}: {'HALT' if halt else 'no halt'} in this stage, after about 2^{steps.bit_length() - 1} steps")
    if halt:
        print("changed list, cell by cell: halt after", cell_by_cell(frame(lists[-1]), 10 * steps), "steps")
