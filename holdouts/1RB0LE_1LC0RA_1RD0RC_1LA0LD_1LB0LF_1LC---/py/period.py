#!/usr/bin/env python3
"""Dangerous stored words of 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- and their period 3 (lean/Period.lean).

A stored word (read towards the head) is dangerous if the machine, in state C with 0110 from the head's cell on, comes to a
source of lean/Gaps.lean or halts, whatever else is on the tape.  The program lists the shortest dangerous words up to a
length, writes each as its gaps (the number of 0s after each 1), and tries every run of gaps of 1 at the lengths 0 to 16.
The twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- has the same words in a mirror.  usage: python3 period.py [LENGTH]
"""
import re
import sys

TABLE = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---"
T = {(q, a): (int(t[3 * a]), 1 if t[3 * a + 1] == "R" else -1, "ABCDEF".index(t[3 * a + 2]))
     for q, t in enumerate(TABLE.split("_")) for a in (0, 1) if t[3 * a] != "-"}
SOURCES = {2: "01101", 3: "10010"}


def run(state, left, right):
    """left: nearest cell first.  Returns 'bad', or the configuration in which an unknown stored cell is needed, or None."""
    left, right = list(left)[::-1], list(right)[::-1]          # both as stacks, nearest cell last
    for _ in range(100000):
        if state in SOURCES and "".join(left[-8:]) == "11010010" and "".join(right[:-6:-1]) == SOURCES[state]:
            return "bad"
        if not right:
            return None
        cell = right.pop()
        if (state, int(cell)) not in T:
            return "bad"
        w, d, state = T[state, int(cell)]
        if d > 0:
            left.append(str(w))
        elif left:
            right += [str(w), left.pop()]
        else:
            return state, "".join(right[::-1]), str(w)
    return None


def allowed(word):
    """No 111, 1100 or 100000 on the stored side, and no gap of 3 except near the head."""
    return not (word.startswith(("111", "1100", "100000")) or (word.startswith("1000") and len(word) >= 7))


def dangerous(limit):
    found, todo = [], [("", 2, "", "0110")]
    while todo:
        word, state, left, right = todo.pop()
        got = run(state, left, right)
        if got == "bad":
            found.append(word)
        elif got and len(word) < limit:
            s, r, w = got
            todo += [(c + word, s, "", c + w + r) for c in "01" if allowed(c + word)]
    return sorted(found, key=lambda x: (len(x), x))


def gaps(word):
    return "".join(str(len(z)) for z in re.findall("1(0*)", word))


def cells(g):
    return "".join("1" + "0" * int(c) for c in g)


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    words = [gaps(w) for w in dangerous(limit) if w[0] == "1"]
    runs = periodic = 0
    for g in words:
        for m in re.finditer("1+", g):
            a, b = g[:m.start()], g[m.end():]
            if a and b:
                row = [run(2, cells(a + "1" * k + b)[::-1], "0110") == "bad" for k in range(17)]
                ok = all(row[k] == row[k + 3] for k in range(4, 14))
                runs, periodic = runs + 1, periodic + ok
                if len(g) < 8 or not ok:
                    print(f"{a}(1^k){b}", "".join("X" if x else "." for x in row), "" if ok else "not periodic")
    print(f"{len(words)} dangerous words of at most {limit} cells; {periodic} of {runs} runs of gaps of 1 have period 3 from length 4 on")
