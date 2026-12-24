"""Write lean/Untouched.lean: the machine can only halt on a cell it has never visited, with untouched tape beyond.

Cells get three values: 0, 1, and 2 = never visited (reads as 0).  A *situation* is the state, the 4 cells left of the
head, the cell under it and the 4 cells right of it.  Farther out only neighbouring cells are constrained: after 0
(going away from the head) comes 1, after 1 anything, after 2 only 2.  The program collects every situation reachable
under these rules and stops if one of them halts anywhere but on untouched tape.

usage: python3 py/untouched.py          (prints the count, writes lean/Untouched.lean)
"""
import os

TM = "1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC".split("_")
NEXT = {0: (1,), 1: (0, 1, 2), 2: (2,)}


def trans(q, h):
    s = TM[q][3 * (h == 1):][:3]
    return None if s == "---" else (int(s[0]), s[1], ord(s[2]) - 65)


def closure():
    start = ((2,) * 4, 0, (2,) * 5)
    seen, todo = {start}, [start]
    while todo:
        l, q, r = todo.pop()
        t = trans(q, r[0])
        if t is None:
            assert r == (2,) * 5, ("halt on visited tape", l, q, r)
            continue
        w, d, p = t
        if d == "R":
            assert l[3] in NEXT[l[2]]
            new = [((w,) + l[:3], p, r[1:] + (y,)) for y in NEXT[r[4]]]
        else:
            assert r[4] in NEXT[r[3]]
            new = [(l[1:] + (y,), p, (l[0], w) + r[1:4]) for y in NEXT[l[3]]]
        for n in new:
            if n not in seen:
                seen.add(n)
                todo.append(n)
    return seen


def key(s):
    k = s[1]
    for d in s[0] + s[2]:
        k = 3 * k + d
    return k


HEAD = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "untouched.lean.in")).read()

if __name__ == "__main__":
    S = sorted(map(key, closure()))
    rows, line = [], ""
    for k in S:
        if len(line) > 105:
            rows.append(line)
            line = ""
        line += f"{k}, "
    rows.append(line.rstrip(", "))
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Untouched.lean")
    open(out, "w").write(HEAD.replace("@KEYS@", "\n  ".join(rows)))
    print(len(S), "situations; no halt on a visited cell")
