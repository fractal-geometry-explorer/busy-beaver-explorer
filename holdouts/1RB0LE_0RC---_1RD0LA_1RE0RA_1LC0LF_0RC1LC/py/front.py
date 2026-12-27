#!/usr/bin/env python3
"""The plain stretch at the left end of the wall of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC.

The wall left of the marker is a list of values (py/rules.py); the plain stretch is the number of 1s it
begins with.  The left end of the tape is reached with a new kind of block only when this stretch is used up.
The left part is treated here as a wall of its own: it is flipped, and then makes its own bounces (merge,
shift, push), each of which appends the value 2, until it is regular again and is flipped the next time.
The real appended values differ now and then, so this is a model; its beginning is what we want to know.

Usage:  front.py table               how one gap after the stretch changes its length
        front.py predict FILE        FILE = output of `c/table BOUNCES 0 flips`: from each flip predict the
                                     next one, and compare the beginning
        front.py drift FILE          average change per flip, over places in the last three recorded walls
"""
import collections
import os
import statistics
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rules as R  # noqa: E402


def ones(v):
    f = 0
    while f < len(v) and v[f] == 1:
        f += 1
    return f


def next_flip(v):
    """v: values of a regular left part (the last may be 0). Values at its next flip, or a message."""
    zero = bool(v) and v[-1] == 0
    t = [0] + [x for y in (v[:-1] if zero else v) for x in R.F(y)]
    t.pop()
    right, n = [3 if zero else 2, 0], 0            # what is right of the place looked at, in reverse order
    while True:
        while t and ((1 <= t[-1] < R.MARK) if len(right) % 2 == 0 else t[-1] == 0):
            right.append(t.pop())
        if not t:
            return right[::-1][1::2], n
        near = right[-(6 + len(right) % 2):][::-1]
        r = R.rule(t[-24:] + near)
        if r is None or r[0] not in R.LOCAL:
            return f"no rule: {R.show(t[-12:] + near)}", n
        if r[1][0] != 0 and len(t) <= 24:
            return f"the stretch is used up: {R.show(r[1][:12])}", n
        del right[len(right) - len(near):]
        t = t[:-24] + r[1][:-2]
        right = [2, 0] + right
        n += 1


def table():
    print("stretch of 30, then k pairs 0 0, then the values w1 w2 w3 2 2 2 2")
    for k in range(1, 7):
        for w in [(1, 1, 1), (1, 1, 5), (1, 2, 2), (1, 5, 2), (2, 1, 1), (2, 2, 2), (5, 2, 2)]:
            t = [0] + [1, 0] * 30 + [0, 0] * k + [x for y in w + (2, 2, 2, 2) for x in (y, 0)][:-1]
            while R.active(t)[0] is not None:
                t = R.rule(t)[1][:-2]
            v = t[1::2]
            print(f"  k={k} w={w}: {ones(v) - 30:+d}, then {' '.join(map(str, v[ones(v):]))}")


def read(path):
    out = []
    for line in open(path):
        if line.startswith("flip "):
            head, body = line.split(":")
            out.append((int(head.split()[1]), [int(x) for x in body.split()[1:-1:2]]))
    return out


def predict(path):
    fl = [x for x in read(path) if len(x[1]) >= 11]
    for i, (n, v) in enumerate(fl):
        p, k = next_flip(v)
        print(f"flip at bounce {n}: {len(v)} values, stretch {ones(v)}; {k} bounces of its own")
        print("   predicted next:", p if isinstance(p, str) else f"stretch {ones(p)}: {' '.join(map(str, p[:16]))}")
        if i + 1 < len(fl):
            print(f"   next flip     : stretch {ones(fl[i + 1][1])}: {' '.join(map(str, fl[i + 1][1][:16]))}")


def drift(path):
    for n, v in read(path)[-3:]:
        d = collections.Counter()
        for j in range(0, min(len(v) - 60, 260)):
            if v[j] != 1:
                p, _ = next_flip([1] * 40 + v[j:j + 60])
                d[ones(p) - 40] += 1
        a = list(d.elements())
        print(f"flip at bounce {n}: {len(a)} places, mean {statistics.mean(a):+.2f}, sd {statistics.pstdev(a):.2f};",
              " ".join(f"{k:+d}:{c}" for k, c in sorted(d.items())))


if __name__ == "__main__":
    if sys.argv[1:] == ["table"]:
        table()
    elif len(sys.argv) == 3 and sys.argv[1] in ("predict", "drift"):
        {"predict": predict, "drift": drift}[sys.argv[1]](sys.argv[2])
    else:
        print(__doc__)
