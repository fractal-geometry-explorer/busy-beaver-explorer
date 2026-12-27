#!/usr/bin/env python3
"""Checks the witnesses of c/rightsplit.cpp with its own simulator.

    python3 rightsplit.py < witness.txt

Each line `u v S n a b` claims: with the left tape a (read from the head outwards), n steps from state D at the blank right end lead to
state S and a right side that ends in u (written from the far end); with v in the place of u the machine then halts, reading the new left
cells b. So u and v need different states in every automaton that knows the right side, reads it from the far end and allows any left tape.
"""
import sys

TABLE = dict(zip("ABCDEF", (r.replace("---", "   ") for r in "1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD".split("_"))))


class Run:
    def __init__(self, left, right, state):
        self.left, self.right, self.state = left, right, state  # nearest cell last
        self.new, self.bits = "", 0

    def step(self):
        """False: halt."""
        read = self.right.pop() if self.right else 0
        write, move, state = TABLE[self.state][3 * read:3 * read + 3]
        if state == " ":
            return False
        if move == "R":
            self.left.append(int(write))
        else:
            self.right.append(int(write))
            if self.left:
                self.right.append(self.left.pop())
            else:
                self.right.append(int(self.new[self.bits]))
                self.bits += 1
        self.state = state
        return True


def main():
    pairs, words = set(), set()
    for line in sys.stdin:
        if line.startswith("#"):
            continue
        u, v, state, steps, a, b = line.split()
        run = Run([], [], "D")
        run.new = a.strip("-")
        for _ in range(int(steps)):
            assert run.step()
        assert run.state == state and run.bits == len(run.new), line
        right = "".join(map(str, run.right)).lstrip("0")  # from the far end, blank cells dropped
        assert right.startswith(u), line
        changed = Run(run.left, [int(c) for c in v + right[len(u):]], state)
        changed.new = b.strip("-")
        for n in range(100000):
            if not changed.step():
                break
        else:
            raise AssertionError(line)
        words |= {u, v}
        pairs.add(frozenset((u, v)))
    missing = [(u, v) for u in words for v in words if u < v and frozenset((u, v)) not in pairs]
    assert not missing, missing
    print(f"checked: {len(words)} words, {len(pairs)} pairs, each pair needs two different states")


main()
