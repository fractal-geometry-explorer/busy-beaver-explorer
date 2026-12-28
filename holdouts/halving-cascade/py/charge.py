"""The charge law of section 16 on random rows of walls: python3 charge.py [ROWS]

Rows of 1 to 4 walls (11, 00, 1111) with gaps of 0 to 3 pairs, 40 random letters each.  After every letter that leaves a row of separate walls,
the charge that came out is compared with the law of lean/Charge.lean."""
import random
import sys
from collections import Counter

WALLS = ["01101", "01001", "0111101"]


def send(t, s):
    """One head of the core in state s into the tape t: the letters handed on, or None (halt, or lost)."""
    p, out = 0, ""
    while p >= 0:
        if p >= len(t):
            if s not in "ab":
                return None
            out, p, s = out + s, len(t) - 1, "f"
            continue
        v = t[p]
        if s == "b":
            t[p], p, s = 1 - v, p + 1, "b" if v else "c"
        elif s == "c" and v:
            t[p], p, s = 0, p + 1, "a"
        elif s == "c":
            if p + 1 >= len(t) or not t[p + 1]:
                return None
            t[p], p, s = 1, p - 1, "f"
        elif s == "a":
            t[p], p, s = (0, p - 1, "f") if v else (1, p + 1, "b")
        else:
            t[p], p, s = 1, p - 1, "f" if v else "a"
    return out if s == "f" else None


def parse(s):
    """The tape as [(pairs of ground, wall), ...] and the pairs at the end, or None if walls touch."""
    row, i, m = [], 0, 0
    while i < len(s):
        k = next((k for k, w in enumerate(WALLS) if s.startswith(w, i) and (s.startswith("01", i + len(w)) or i + len(w) == len(s))), None)
        if k is not None:
            row, i, m = row + [(m, k)], i + len(WALLS[k]), 0
        elif s.startswith("01", i):
            i, m = i + 2, m + 1
        else:
            return None
    return row, m


def charge(row, end):
    """The charge of the walls and the sign of the row."""
    sign, total = (-1) ** end, 0
    for m, k in reversed(row):
        total += sign * (-1 if k == 0 else 1)
        sign *= (-1) ** (m + (k == 2))
    return total, sign


def chi(w):
    return w.count("b") - w.count("a")


def main(rows):
    random.seed(1)
    seen = Counter()
    for _ in range(rows):
        s = "01" * 12 + "".join(random.choice(WALLS) + "01" * random.randint(0, 3) for _ in range(random.randint(1, 4))) + "01" * 12
        start = parse(s)
        if start is None:
            continue
        p0, sign = charge(*start)
        t, came, went = list(map(int, s)), 0, 0
        for _ in range(40):
            x = random.choice("ba")
            o = send(t, x)
            if o is None:
                break
            came, went = came + chi(x), went + chi(o)
            now = parse("".join(map(str, t)))
            if now:
                p, e = charge(*now)
                seen[len(start[0]) - len(now[0]), (went - sign * came - (p - p0)) % 3 == 0 and e == sign] += 1
    for (gone, ok), n in sorted(seen.items()):
        print(f"{gone} walls gone: the law {'holds' if ok else 'fails'} in {n} states")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20000)
