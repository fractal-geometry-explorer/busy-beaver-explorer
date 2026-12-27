"""Exact check of the rule that turns two rolled-up fives into one block of eleven.

With F = 0 1^5 0 1^11 0 1^9 0 1^5 0 1^9 0 1^5 0 1^4 (55 cells) and u = 110111010110, for every left tape X
and every right tape Y, in 346 steps:

    X u [A>1] F Y   -->   X [A>1] F 111011111111 Y

where [A>1] is the head in state A on a 1, and the 1 under the head on the right-hand side is the first
cell of u.  The run stays inside the 68 cells shown, so running it once proves it for every X and Y.
"""
TABLE = "1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA".split("_")
FRONT = "".join("0" + "1" * k for k in (5, 11, 9, 5, 9, 5, 4))
UNIT = "110111010110"
STEPS = 346


def run(tape, pos, state, steps):
    tape = [int(c) for c in tape]
    for _ in range(steps):
        assert 0 <= pos < len(tape), "the head left the window"
        action = TABLE[state][3 * tape[pos]:3 * tape[pos] + 3]
        assert action != "---", "halt"
        tape[pos] = int(action[0])
        pos += 1 if action[1] == "R" else -1
        state = ord(action[2]) - ord("A")
    return "".join(map(str, tape)), pos, state


def main():
    assert len(FRONT) == 55
    tape, pos, state = run(UNIT + "1" + FRONT, len(UNIT), 0, STEPS)
    assert (tape, pos, state) == ("1" + FRONT + "111011111111", 0, 0), (tape, pos, state)
    print("rule holds: %d steps, inside %d cells" % (STEPS, len(tape)))


if __name__ == "__main__":
    main()
