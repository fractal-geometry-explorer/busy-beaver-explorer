"""The complete rule list of this machine (lean/Complete.lean, `next`) in Python.

usage: complete.py check   compares every rule with the machine on 6,000 random tapes, 40 rules each (about 10 s)
       complete.py pairs   first two blocks (x, y) from which a visit meets a second value 0, 1, 2, 3 or 5 before x
                           is used up (x < 2,000, y < 200; about 10 s)

States: (phase, g, left, m, right).  D: m + 1 ones right of a 0, g zeros behind.  F, C: m ones, g + 1 zeros behind.
left: finished blocks (a, h), nearest first, a + 1 ones and h + 1 zeros beyond.  right: c is a 0 and c + 1 ones.
"""
import random
import sys

TABLE = {}
for i, s in enumerate("1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF".split("_")):
    for b in (0, 1):
        t = s[3 * b:3 * b + 3]
        TABLE["ABCDEF"[i], b] = None if t == "---" else (int(t[0]), 1 if t[1] == "R" else -1, t[2])


def push(g, left):
    if not left:
        return [(0, 0)]
    if g == 0:
        return [(left[0][0] + 1, left[0][1])] + left[1:]
    return [(0, g - 1)] + left


def next_state(s):
    """The next state, or None where the machine halts."""
    phase, g, left, m, right = s
    if phase == "D":
        if left and g == 0:
            return None
        if left and g == 1:
            (a, h), rest = left[0], left[1:]
            return "D", h, rest, a + 1, [m] + right
        return "F", 2, push(g - 2, left), m, right
    if phase == "F":
        if m:
            return "C", g + 1, left, m - 1, right
        if right:
            return "F", g + 2, left, right[0], right[1:]
        return "C", g + 2, left, 0, []
    (a, h), rest = left[0], left[1:]
    ones, beyond = (right[0] + 1, right[1:]) if right else (0, [])
    if m == 0:
        n = g + 2 + ones
        return ("D", h, rest, a - 1, [n - 1] + beyond) if a else ("C", 0, push(h, rest), n, beyond)
    if g == 0:
        return "D", h, rest, a + m - 1, [ones + 1] + beyond
    if m == 1:
        return "C", 0, push(g - 1, left), ones + 2, beyond
    return "D", g - 1, left, m - 2, [ones + 1] + beyond


def tape(s):
    phase, g, left, m, right = s
    behind = "0" * (g if phase == "D" else g + 1)
    for a, h in left:
        behind += "1" * (a + 1) + "0" * (h + 1)
    ahead = "0" + "1" * (m + 1) if phase == "D" else "1" * m
    for c in right:
        ahead += "0" + "1" * (c + 1)
    return behind[::-1], ahead


def follows(s, t):
    """Does the machine go from state s to state t (or, for t None, halt after one step)?"""
    left, right = tape(s)
    pad = 60
    cells = [0] * pad + [int(c) for c in left + right] + [0] * pad
    pos, q = pad + len(left), s[0]
    if t is not None:
        behind, ahead = tape(t)
        want = behind.lstrip("0"), ahead.rstrip("0")
    for _ in range(4 * len(cells)):
        act = TABLE[q, cells[pos]]
        if act is None:
            return False
        cells[pos], pos, q = act[0], pos + act[1], act[2]
        if t is None:
            return TABLE[q, cells[pos]] is None
        if q == t[0] and "".join(map(str, cells[pos:])).rstrip("0") == want[1] \
                and "".join(map(str, cells[:pos])).lstrip("0") == want[0]:
            return True
    return False


def check():
    random.seed(5)
    rules = halts = 0
    for _ in range(6000):
        left = [(random.choice([0, 1, 2, 3, 7]), random.randint(0, 6)) for _ in range(random.randint(0, 3))]
        right = [random.choice([0, 1, 2, 3, 4, 8]) for _ in range(random.randint(0, 3))]
        s = "D", random.randint(0, 8), left, random.choice([0, 1, 2, 3, 4, 5, 9]), right
        for _ in range(40):
            t = next_state(s)
            assert follows(s, t), (s, t)
            if t is None:
                halts += 1
                break
            rules += 1
            s = t
    print(f"{rules} rules and {halts} halts agree with the machine")


def pair_is_bad(x, y):
    while x != 2:
        j, r = divmod(x, 3)
        if r == 2:
            x, y = j, y + 2 * j + 5
        elif r == 0:
            x, y = j + 1, y + 2 * j
        else:
            cur = y + 2 * j
            if cur in (0, 1, 2, 3, 5):
                return True
            k, r = divmod(cur, 3)
            x, y = j + 2, k + {1: 1, 0: 0, 2: -1}[r]
    return False


def pairs():
    bad = [(x, y) for x in range(1, 2000) for y in range(1, 200) if pair_is_bad(x, y)]
    print(len(bad), "pairs; first blocks", sorted({x for x, _ in bad}), "largest second block", max(y for _, y in bad))


if __name__ == "__main__":
    {"check": check, "pairs": pairs}[sys.argv[1]]()
