"""How many cells of the block of 1s at the right end can a left part destroy?  Rows of 111101011 take more the longer they are.

The tape is LEFT, 0, a block of BLOCK ones, 0 1 0 11111 and the head behind it in state B, the shape of the real tape at a visit to
the right end.  Printed: the largest loss of the block seen at a visit to the right end, over at most 300 visits.

    python3 py/rows_lose.py        # 1 s
"""
import re

TABLE = "1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF"
RULE = [None if t[2] == "-" else (int(t[0]), 1 if t[1] == "R" else -1, "ABCDEF".index(t[2]))
        for s in TABLE.split("_") for t in (s[:3], s[3:])]


def worst_loss(left, block, visits=300, steps=3_000_000):
    tape = [0] * 200 + [int(c) for c in left] + [0] + [1] * block + [0, 1, 0] + [1] * 5 + [0] * 3000
    head = 201 + len(left) + block + 8
    state, right, inside, loss, seen = 1, head, True, 0, 0
    for _ in range(steps):
        rule = RULE[2 * state + tape[head]]
        if rule is None:
            return "halt"
        tape[head], move, state = rule
        head += move
        right = max(right, head)
        now = head >= right - 6
        if now and not inside:  # back at the right end: the last long run of 1s is the block
            end = "".join(map(str, tape[: right + 1])).rstrip("0")
            runs = [m for m in re.finditer("1+", end[-block - 60:]) if len(m.group()) > 9]
            length = len(runs[-1].group()) if runs else 0
            loss = max(loss, block - length)
            seen += 1
            if length >= block + 24 or seen >= visits:
                break
        inside = now
        if head < 5:
            break
    return loss


if __name__ == "__main__":
    for copies in (13, 26, 52, 104, 208):
        left = "111101011" * copies
        print(len(left), "cells:", [worst_loss(left, block) for block in (400, 401, 402, 403)])
