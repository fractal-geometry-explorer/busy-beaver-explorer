#!/usr/bin/env python3
"""Drive 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC into a halt by choosing only the counter.

A cycle start is state B on the 0 of `0 1 (001)^N`, and on the left (nearest cell first) 1 1 1, blocks (011)^k 0111
and an end piece.  Its reach is d = (N - 1) / 2 - (number of blocks).  This script starts from 50 blocks of size 2
and the end piece 01, runs every cycle cell by cell, and before each cycle replaces the counter, and nothing else,
so that the reach is the next one of a fixed list.  It prints the last blocks and the end piece at each cycle start.

usage: drain.py [REACH ...]      default: 9 -5 -4, then -5 seventeen times, then 0      (two seconds)
"""
import re
import sys

TABLE = {  # state: (write, move, next state) on 0 and on 1
    "A": ((1, 1, "B"), None), "B": ((0, 1, "C"), (0, -1, "F")), "C": ((1, -1, "D"), (0, 1, "E")),
    "D": ((1, 1, "C"), (0, -1, "B")), "E": ((1, 1, "D"), (1, 1, "A")), "F": ((1, -1, "B"), (0, -1, "C"))}
START = re.compile(r"01(001)+0*")


def cycle(left, n):
    """Run from the cycle start (left, n) to the next one; returns (steps, new left side), or (steps, None) at a halt."""
    size = 8 * (len(left) + 3 * n) + 1000
    tape = [0] * size
    p = size // 2
    for i, c in enumerate(left):
        tape[p - 1 - i] = int(c)
    for i, c in enumerate("01" + "001" * n):
        tape[p + i] = int(c)
    state, steps = "B", 0
    while True:
        if state == "B" and steps and not tape[p] and tape[p + 1] and tape[p - 3:p] == [1, 1, 1]:
            if START.fullmatch("".join(map(str, tape[p:]))):
                return steps, "".join(map(str, tape[:p][::-1])).rstrip("0")
        rule = TABLE[state][tape[p]]
        if rule is None:
            return steps, None
        tape[p], move, state = rule
        p += move
        steps += 1


def read(left):
    """Sizes of the blocks, nearest first, and the end piece."""
    rest, blocks = left[3:], []
    while m := re.match(r"((?:011)*)0111", rest):
        blocks.append(len(m[1]) // 3)
        rest = rest[m.end():]
    return blocks, rest


def main():
    reaches = [int(a) for a in sys.argv[1:]] or [9, -5, -4] + [-5] * 17 + [0]
    left = "111" + "0110110111" * 50 + "01"
    for d in reaches:
        blocks, end = read(left)
        n = 2 * (len(blocks) + d) + 1
        print(f"{len(blocks)} blocks, last {blocks[-4:]}, end {end}: N = {n} (reach {d})", flush=True)
        steps, left = cycle(left, n)
        if left is None:
            print(f"halts after {steps} steps of this cycle")
            return
    print("no halt")


if __name__ == "__main__":
    main()
