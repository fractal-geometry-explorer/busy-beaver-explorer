"""A tape to the left of the head for which an excursion halts.

halting_left.txt holds 10,784 cells in hexadecimal, the cell next to the head first.  The machine is started in state A
on a 0, with these cells to its left and blank tape everywhere else.  A plain simulation checks that it halts, and that
it does so within one excursion: state A never stands on blank tape at the right end of the written tape again.
"""
import os

TM = "1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---"
CELLS = 10784


def left_cells():
    text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "halting_left.txt")).read()
    digits = "".join(text.split())
    return [int(c) for c in bin(int("1" + digits, 16))[3:]][:CELLS]


def run(left, limit=10**8):
    """(steps, state, returned) at the halt; returned tells whether A stood on blank tape at the right end on the way."""
    table = [[(int(r[0]), 1 if r[1] == "R" else -1, ord(r[2]) - 65) if r[0] != "-" else None
              for r in (row[:3], row[3:])] for row in TM.split("_")]
    room = 10**6
    tape = bytearray(len(left) + 1 + room)
    origin = len(left) + 1
    for i, c in enumerate(left):
        tape[origin - 1 - i] = c
    pos, state, end, returned = origin, 0, origin, False     # end: first cell right of the written tape
    for steps in range(limit):
        if state == 0 and steps and pos >= end:
            returned = True
        rule = table[state][tape[pos]]
        if rule is None:
            return steps, "ABCDEF"[state], returned
        tape[pos], move, state = rule
        if pos >= end:
            end = pos + 1
        pos += move
        if pos < 1:
            raise SystemExit("ran off the left end of the given cells")
    raise SystemExit("no halt within the limit")


if __name__ == "__main__":
    left = left_cells()
    steps, state, returned = run(left)
    print(f"{len(left)} cells to the left: halt in state {state} after {steps:,} steps; "
          f"{'several excursions' if returned else 'one excursion'}")
    assert (len(left), steps, state, returned) == (CELLS, 6884155, "F", False)
