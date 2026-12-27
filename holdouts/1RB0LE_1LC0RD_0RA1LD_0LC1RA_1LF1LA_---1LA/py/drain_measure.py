"""The measure of lean/Drain.lean: check its closed form and compute its table.

usage: drain_measure.py check N    compare the closed form `ev` with the machine for all words of at most N cells
       drain_measure.py table      compute the table for the 7 cells next to the blocks (the list `table` in Drain.lean)

A word L is written nearest cell first and stands between the blocks `011` and the head, at a moment when A reads `1 0`.
`ev` gives the word at the next such moment, the blocks taken and the bounces.  The measure is

    |L| + (2 if L starts with 1 1) + table[the 7 cells next to the blocks]

and has to drop by at least 9 per block and 3 per bounce.  The table is the least solution of these inequalities for
words of at most 9 cells together with the ones for the 7 cells alone (`tab_le`), which carry the rest.
"""
import itertools
import sys

TABLE = "1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA".split("_")
P = 7


def img(s, L):
    out = []
    for i, c in enumerate(L):
        if c == 1:
            out.append(s)
            s ^= 1
        elif s == 0:
            out.append(1)
        else:
            return (*out, 1, *L[i + 1:]), 0, 0
    return ((*out, 0), 0, 1) if s == 0 else ((*out, 1, 0, 1), 1, 0)


def ex(Q):
    while True:
        if not Q:
            return (1, 1, 0), 1
        if Q[0] == 1:
            return Q, 0
        if len(Q) == 1:
            return (1, 0), 1
        Q = Q[2:]


def ev(L):
    w, blocks, bounces = img(0, L)
    r, more = ex(w)
    return r, blocks + more, bounces


def machine(L):
    left, right, q, blocks, bounces, first = list(reversed(L)), [None, 0, 1], 0, 0, 0, True
    while first or not (q == 0 and right[-1] == 1 and right[-2] == 0):
        first = False
        b = right.pop()
        write, move, new = TABLE[q][3 * b:3 * b + 3]
        q = ord(new) - 65
        if move == "R":
            left.append(int(write))
            continue
        right.append(int(write))
        if left:
            right.append(left.pop())
        elif q in (4, 5):
            left, q, bounces = [0], 3, bounces + 1
        else:
            left, blocks = [0, 1], blocks + 1
            right.append(1)
    return tuple(reversed(left)), blocks, bounces


def allowed(L):
    return all(a or b for a, b in zip(L, L[1:]))


def only_blocks(L):
    return L == (1, 1, 0) * (len(L) // 3)


def starts(n_max):
    for n in range(1, n_max + 1):
        for L in itertools.product((1, 0), repeat=n):
            if L[0] and allowed(L) and not only_blocks(L):
                yield L


def table():
    top = lambda L: 2 if L[:2] == (1, 1) else 0
    key = lambda L: L[-P:]
    rules, F = [], {}
    for L in starts(P + 2):
        new, blocks, bounces = ev(L)
        cost = 9 * blocks + 3 * bounces - len(L) - top(L)
        if new == (1, 1, 0) and ex(img(0, L)[0])[1]:        # the last block taken is given back: the drain is over
            F[key(L)] = max(F.get(key(L), 0), cost - 9)
        else:
            rules.append((key(new), cost + len(new) + top(new), key(L)))
    for L in itertools.product((1, 0), repeat=P):
        for s in (0, 1):
            if allowed(L):
                w, blocks, bounces = img(s, L)
                rules.append((key(w), 12 * blocks + 4 * bounces - 4, key(L)))
    changed = True
    while changed:
        changed = False
        for a, c, b in rules:
            if F.get(a, 0) + c > F.get(b, 0):
                F[b], changed = F.get(a, 0) + c, True
    out = [0] * 2 ** (P + 1)
    for L, v in F.items():
        out[int("1" + "".join(map(str, L)), 2)] = v
    return out


if __name__ == "__main__":
    if sys.argv[1] == "check":
        words = list(starts(int(sys.argv[2])))
        assert all(ev(L) == machine(L) for L in words)
        print(f"{len(words)} words: the closed form agrees with the machine")
    else:
        t = table()
        print(f"largest entry {max(t)}")
        print(t)
