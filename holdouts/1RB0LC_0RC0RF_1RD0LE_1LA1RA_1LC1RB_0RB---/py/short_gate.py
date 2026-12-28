"""The marker comes to a gate in front of a gate of one word: what becomes of the short gate?  (README of the partner
1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC, "Fronts of odd length")

usage: python3 short_gate.py

Every tape is simulated cell by cell, no fitted rule: a gate of n words with the flag f, a gate of one word with the flag g, a
gate of m words with the flag b, then 60 words and a counter's tail.  The marker comes in, and 11 more visits follow.
Prints for each parity of n + f how often the short gate is still there and how often its two neighbours are one gate.
"""
import collections
import itertools
import re

from tick import M

TABLE = {(q, b): None if s[3 * b:3 * b + 3] == "---" else (int(s[3 * b]), s[3 * b + 1], s[3 * b + 2])
         for q, s in zip("ABCDEF", M.split("_")) for b in (0, 1)}
VISITS = 12


def visit(cells):
    """`L 1 B> X` to `L C> 1 1 Y`: gives `0 Y`, the part for the next visit."""
    right, left, state = [int(x) for x in reversed(cells)], [1], "B"
    while True:
        write, move, state = TABLE[state, right.pop() if right else 0]
        if move == "R":
            left.append(write)
            continue
        right += [write, left.pop()]
        if not left:
            assert state == "C" and right[-2:] == [1, 1]
            return "0" + "".join(map(str, reversed(right[:-2])))


def main():
    seen = collections.Counter()
    for n, m in itertools.product(range(40, 48), range(50, 54)):
        for f, g, b in itertools.product("01", repeat=3):
            # a gate ends in `0 flag`, and the first 0 of the next part is left out
            X = ("001010" + "0010" * n + "0" + f + "010" + "0" + g + ("0010" * m)[1:] + "0" + b
                 + ("0010" * 60)[1:] + "0011")
            for _ in range(VISITS):
                X = visit(X)
            first = len(re.match("(0010)*", X)[0]) // 4
            seen[(n + int(f)) % 2, f"one gate of n + m + {first - n - m} words" if first > n + 20 else "short gate left"] += 1
    for (odd, what), times in sorted(seen.items()):
        print(f"n + f {'odd' if odd else 'even'}: {what}, {times} times")


if __name__ == "__main__":
    main()
