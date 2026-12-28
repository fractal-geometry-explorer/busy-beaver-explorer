"""The marker comes to a gate with a short gate behind it: do the rules for gates hold down to the last word, and when does
the short gate vanish?  (README of the partner 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC, "Gates that are used up")

usage: python3 short_gate.py          (12 s)

A gate of n words with the flag f, a gate of 1 to 4 words, a gate of m words, then 80 words and a counter's tail.  The marker
comes in, and 50 more visits follow, cell by cell, with no fitted rule.  After each visit the tape is compared with the rules
for gates (`marker` and `visit_gate` below; in Lean: lean/NestVisits.lean for gates that keep a word, lean/UsedUp.lean for the last words).  Prints how often they
hold for all visits, and how often the short gate would have to give off a word that it does not have.
"""
import collections
import itertools

from tick import M

TABLE = {(q, b): None if s[3 * b:3 * b + 3] == "---" else (int(s[3 * b]), s[3 * b + 1], s[3 * b + 2])
         for q, s in zip("ABCDEF", M.split("_")) for b in (0, 1)}
JOINTS = ["", "001010", "00", "011010", "001110"]        # nothing, the marker, the three waiting phases
VISITS = 50


class UsedUp(Exception):
    pass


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


def tape(gates, rest=""):
    """Gates (words, flag, joint) as cells: a gate ends in `0 flag`, and the first 0 of what follows is left out."""
    for n, f, j in reversed(gates):
        rest = "0010" * n + f"0{f}" + (JOINTS[j] + rest)[1:]
    return rest


def word_off(gates, i):
    if i < len(gates):
        if not gates[i][0]:
            raise UsedUp
        gates[i][0] -= 1


def visit_gate(gates, i):
    if i == len(gates):
        return
    g = gates[i]
    if g[1]:
        g[1] = 0
    elif g[2] == 0:
        g[1] = 1
        visit_gate(gates, i + 1)
    elif g[2] == 1:
        g[1:] = [1, 0]
        marker(gates, i + 1)
    elif g[2] == 2:
        g[2] = 3
        word_off(gates, i + 1)
    elif g[2] == 3:
        g[2] = 4
    else:
        g[1:] = [1, 1]
        visit_gate(gates, i + 1)


def marker(gates, i):
    if i == len(gates):
        return
    n, f, joint = gates[i]
    assert joint == 0
    word_off(gates, i + 1)
    for _ in range((n + 1) // 2 if f else n // 2 + 1):
        visit_gate(gates, i + 1)
    gates[i][:] = [n + 2, 0, 2] if (n + f) % 2 else [n + 1, 1, 1]


def main():
    seen = collections.Counter()
    for n, short, m in itertools.product(range(20, 24), range(1, 5), (50, 51)):
        for f, g, b in itertools.product((0, 1), repeat=3):
            gates = [[n, f, 0], [short, g, 0], [m, b, 0]]
            X = "001010" + tape(gates, "0010" * 80 + "0011")
            end = "the rules hold"
            try:
                marker(gates, 0)
                for _ in range(VISITS):
                    X = visit(X)
                    assert X.startswith(tape(gates)), (n, f, short, g, m, b)
                    visit_gate(gates, 0)
            except UsedUp:
                end = "the short gate is used up"
            seen[short, (n + f) % 2, end] += 1
    for (short, odd, end), times in sorted(seen.items()):
        print(f"short gate of {short}, n + f {'odd' if odd else 'even'}: {end}, {times} times")


if __name__ == "__main__":
    main()
