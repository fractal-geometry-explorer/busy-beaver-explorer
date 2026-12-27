#!/usr/bin/env python3
"""The trips of an excursion as moves on a list of blocks (README, "Trips as moves on block lists").

An edge word (state, [N, c1, c2, ...]) is the tape right of the head when the head is about to read an unread left
cell: (01)^N 0 (01)^c1 0 (01)^c2 ..., after an overhang 1 in state C and 0 in state E. A trip reads one left cell and
runs the plain machine until the next edge moment ("end": the head stands on blank tape in state A).

  block_moves.py            check the moves of the README for all short block lists (half a minute)
  block_moves.py E 9,5,2,4 1     one trip: state, blocks, value of the unread cell
"""
import itertools
import sys

TABLE = "1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---".split("_")
RULE = {}
for _s, _row in enumerate(TABLE):
    for _b in (0, 1):
        _t = _row[3 * _b:3 * _b + 3]
        RULE[_s, _b] = None if _t == "---" else (int(_t[0]), 1 if _t[1] == "R" else -1, ord(_t[2]) - 65)
OVERHANG = {"B": [], "C": [1], "E": [0]}


def trip(state, blocks, cell):
    """'end', 'HALT', ('odd', state, tape) for a tape that is no block list, or (state, blocks)."""
    tape = [cell] + OVERHANG[state]
    for i, c in enumerate(blocks):
        tape += ([0] if i else []) + [0, 1] * c
    pos, s = 0, ord(state) - 65
    while pos >= 0:
        if pos >= len(tape):
            tape.append(0)
        if s == 0 and not any(tape[pos:]):
            return "end"
        rule = RULE[s, tape[pos]]
        if rule is None:
            return "HALT"
        tape[pos], move, s = rule
        pos += move
    while tape and not tape[-1]:
        tape.pop()
    name = chr(65 + s)
    rest = tape[len(OVERHANG[name]):]
    if name not in OVERHANG or tape[:len(OVERHANG[name])] not in (OVERHANG[name], []):
        return "odd", name, tape
    out, i = [0], 0
    while i < len(rest):
        if rest[i]:
            return "odd", name, tape
        if i + 1 < len(rest) and rest[i + 1]:
            out[-1] += 1
            i += 2
        else:
            out.append(0)
            i += 1
    return name, out


def lists(length, top):
    """Lists of 0 to `length` blocks of size at most `top`; the last block is not empty."""
    for n in range(length + 1):
        for r in itertools.product(range(top + 1), repeat=n):
            if not r or r[-1]:
                yield list(r)


def check():
    """The three simple moves, and that the first block does not matter for a trip from E into a cell 1."""
    simple = passes = back = odd = 0
    halts = set()
    for r in lists(5, 6):
        for n in range(3, 9):
            assert trip("B", [n] + r, 0) == ("C", [n] + r)
            assert trip("B", [n] + r, 1) == ("E", [n] + r)
            assert trip("C", [n] + r, 1) == ("B", [n + 1] + r)
            assert trip("E", [n] + r, 0) == ("C", [2, n - 2] + r)
            simple += 4
        seen = set()
        for n in range(3, 9):
            t = trip("E", [n] + r, 1)
            assert t != "HALT"
            u = trip("C", [n] + r, 0)
            if u == "HALT":
                halts.add(tuple(r))
            for x in (t, u):  # a list that comes back has fewer blocks
                assert x in ("end", "HALT") or x[0] == "odd" or len(x[1]) < 1 + len(r)
            passes += 2
            seen.add(t if t == "end" else "odd" if t[0] == "odd" else (t[0], t[1][0] - n, tuple(t[1][1:])))
        assert len(seen) == 1, (r, seen)
        back += seen != {"end"}
        odd += seen == {"odd"}
    print(f"{simple:,} simple moves and {passes:,} longer trips as stated; "
          f"{back:,} block lists behind the first block come back from E, {odd:,} of them not as a "
          "block list")
    assert halts == {(4, 0, 0, 0, d) for d in range(1, 7)}
    print("the only halts: from C into a cell 0 with 4, 0, 0, 0, d behind the first block")
    n = 9
    for front, gain, state, new in RULES:
        for d in range(4, 12):
            for tail in ([], [0, 3], [2, 5]):
                got = trip("E", [n] + front + [d] + tail, 1)
                assert got == (state, [n + gain] + [d + x if isinstance(x, int) and x <= 0 else int(x) for x in new] + tail), \
                    (front, d, tail, got)
    print(f"the {len(RULES)} example rules hold for d = 4 to 11 and three different tails")
    for n in (2, 3, 4, 5):
        print(f"C, first block {n}, then 2, 1, 1, 3, cell 0:", trip("C", [n, 2, 1, 1, 3], 0))


# E, first block N, then `front`, then a block d >= 4, cell 1  ->  state, N + gain, then `new` (strings are block sizes,
# numbers are added to d)
RULES = [
    ([0], 2, "C", [-1]),
    ([2, 0], 4, "C", ["1", -2]),
    ([3], 6, "C", [-2]),
    ([5, 2], 6, "C", ["3", -1]),
    ([5, 5], 6, "C", ["7", -2]),
    ([5, 7, 2], 6, "C", ["7", "3", -1]),
    ([5, 7, 5], 6, "C", ["7", "7", -2]),
    ([2, 2, 2], 4, "C", ["1", "3", -1]),
    ([2, 2, 5], 4, "C", ["1", "7", -2]),
    ([6, 2, 1], 12, "C", [-1]),
    ([1, 1, 3], 9, "C", [-2]),
    ([1, 4, 3], 12, "C", [-2]),
    ([1, 4, 0], 8, "C", [-1]),
]

if __name__ == "__main__":
    if len(sys.argv) == 4:
        print(trip(sys.argv[1], [int(x) for x in sys.argv[2].split(",")], int(sys.argv[3])))
    else:
        check()
