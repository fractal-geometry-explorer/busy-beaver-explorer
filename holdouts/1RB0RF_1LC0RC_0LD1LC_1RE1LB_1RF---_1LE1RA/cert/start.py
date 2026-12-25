#!/usr/bin/env python3
"""The first moment at which the run from blank tape, started in the given state, is at a word the automaton accepts.

usage: python3 cert/start.py D_e STATE        prints the step, the number of wall blocks and the word

The head is in C at the left end of the written cells, on a 0.  The cells to the right are then x1 1 x2 1 ... xn 1,
and the word is xn ... x2 without the first cell x1, which says which of the two kinds of configuration it is.
"""
import re
import sys

TABLE = "1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA".split("_")
LIMIT = 30_000_000


def load(name):
    lines = open(name).read().split("\n")
    return [tuple(map(int, line.split())) for line in lines[1:int(lines[0]) + 1]]


def accepts(dfa, word):
    q = 0
    for c in word:
        q = dfa[q][0 if c == "1" else 1]
        if q < 0:
            return False
    return dfa[q][2] == 1


def words(cells):
    """The words that the cells from the head to the right end can be read as."""
    for first, offset in (("0", 0), ("1", 1)):
        b = cells[offset:]
        b = b[:len(b) // 2 * 2].rstrip("0")
        if b and len(b) % 2 == 0 and set(b[1::2]) == {"1"} and b[0] == first:
            yield b[2::2][::-1]


def main():
    dfa, state = load(sys.argv[1]), "ABCDEF".index(sys.argv[2])
    rules = {}
    for i, row in enumerate(TABLE):
        for b in (0, 1):
            w, d, s = row[3 * b:3 * b + 3]
            rules[i, b] = None if w == "-" else (int(w), 1 if d == "R" else -1, "ABCDEF".index(s))
    tape = bytearray(100_000)
    p = lo = hi = 50_000
    for n in range(LIMIT):
        if state == 2 and tape[p] == 0 and p <= lo:
            for word in words("".join(map(str, tape[p:hi + 2]))):
                if accepts(dfa, word):
                    print(n, re.match("(110)*", word).end() // 3, word)
                    return
        lo, hi = min(lo, p), max(hi, p)
        tape[p], d, state = rules[state, tape[p]]
        p += d
    sys.exit("no accepted word found")


if __name__ == "__main__":
    main()
