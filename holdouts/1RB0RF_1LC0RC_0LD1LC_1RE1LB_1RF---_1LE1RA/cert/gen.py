#!/usr/bin/env python3
"""Write lean/WallData.lean from an automaton file: python3 cert/gen.py D_e > lean/WallData.lean

An automaton file has the number of states on its first line and then one line for each state: its successor on 1, its
successor on 0 (-1 for none) and whether it accepts.
"""
import sys

DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"
HEAD = '''/-!
# The automaton of the wall proof

Written by `cert/gen.py`; `Never.lean` checks it, so nothing about how it was found has to be trusted.  Seven characters
for each state: the successor on `0` and on `1` (three digits in base 64 each) and whether it accepts.
-/

set_option autoImplicit false

namespace H49956

def wallData : String := "'''


def digits(q):
    return DIGITS[q >> 12] + DIGITS[q >> 6 & 63] + DIGITS[q & 63]


def main():
    lines = open(sys.argv[1]).read().split("\n")
    n = int(lines[0])
    assert n < 64 ** 3
    states = []
    for line in lines[1:n + 1]:
        on1, on0, accepts = map(int, line.split())
        # a missing successor is written as n, which is not a state
        states.append(digits(n if on0 < 0 else on0) + digits(n if on1 < 0 else on1) + str(accepts))
    print(HEAD)
    for i in range(0, n, 14):
        print("".join(states[i:i + 14]))
    print('"\n\nend H49956')


if __name__ == "__main__":
    main()
