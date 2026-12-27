"""The map of 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC on (k, R), with exact step counts.

Tape: blank, k ones, then the head in state D on the first cell of the finite word R, then blank.  lean/TripMap.lean
proves the same map (`next`).

  python3 trip_map.py random 3000   random (k, R) against the plain machine: same tape at exactly the same step, same halts
  python3 trip_map.py run 1e7       the run from blank tape (from step 3: k = 3, R empty) against the plain machine
  python3 trip_map.py small 7 5     every start with k <= 5 and a word R of at most 7 cells, for 1,000 moves or until R
                                    is longer than 150 cells: how many halt
"""
import itertools
import random
import sys

TM = "1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC".split("_")


def rewrite(r):
    """Pass the words 11 and 100; the first place where neither fits is changed: 0 -> 111, 101 -> 10010.
    Returns the new word and the steps of the trip."""
    r = r + "0" * 4
    i = n = 0
    while True:
        if r[i] == "0":
            return r[:i] + "111" + r[i + 1:], n + 2
        if r[i + 1] == "1":
            i += 2
        elif r[i + 2] == "0":
            i += 3
        else:
            return r[:i] + "10010" + r[i + 3:], n + 8
        n += 8
        if i + 4 > len(r):
            r += "0" * 4


def last(r):
    """The trip when no 1 is left (k = 0): the word at the visit of the left end, and the steps until then."""
    r = r + "0" * 4
    if r[0] == "0":
        return "1" + r[1:], 2
    if r[1] == "1":
        return "100" + r[2:], 5
    if r[2] == "0":
        new, n = rewrite(r[3:])
        return "11" + new, n + 7
    return "1110" + r[3:], 7


def visit(y):
    """State A on the first cell of y, blank tape on its left: (k, R, steps), or None if the machine halts."""
    y = y + "0" * 4
    n = y.index("0")
    if y[n + 1] == "1":
        return None, None, n + 1
    if y[n + 2] == "0":
        return n + 3, y[n + 3:], n + 3
    return n + 1, "10" + y[n + 3:], n + 3


def move(k, r):
    if k >= 2:
        r, n = rewrite(r)
        return k - 2, r, n
    y, n = rewrite(r) if k else last(r)
    if k:
        n += 2
    k, r, m = visit(y)
    return k, r, n + m


def plain(k, r, limit):
    """Follows the plain machine; at step limit returns (state, word left of the head, word from the head on)."""
    cells = [0] * (limit + 5) + [1] * k + [int(x) for x in r] + [0] * (limit + 5)
    p, q = limit + 5 + k, 3
    for n in range(limit):
        a = TM[q][3 * cells[p]:3 * cells[p] + 3]
        if a == "---":
            return "halt", n, None
        cells[p] = int(a[0])
        p += 1 if a[1] == "R" else -1
        q = ord(a[2]) - 65
    a = TM[q][3 * cells[p]:3 * cells[p] + 3]
    if a == "---":
        return "halt", limit, None
    return "ABCDEF"[q], "".join(map(str, cells[:p])).lstrip("0"), "".join(map(str, cells[p:])).rstrip("0")


def check_random(count):
    rnd = random.Random(1)
    moves = halts = 0
    for _ in range(count):
        k = rnd.randrange(8)
        r = "".join(rnd.choice(["11", "11", "100", "0", "1", "00100", "101"]) for _ in range(rnd.randrange(12)))
        for _ in range(12):
            k1, r1, n = move(k, r)
            got = plain(k, r, n)
            if k1 is None:
                assert got[0] == "halt" and got[1] == n, (k, r, got)
                halts += 1
                break
            assert got == ("D", "1" * k1, r1.rstrip("0")), (k, r, got, k1, r1)
            k, r = k1, r1.rstrip("0")
            moves += 1
    print(f"{moves} moves and {halts} halts agree with the plain machine, tape and step count")


def check_run(tmax):
    size = 100000
    cells, p, q, n = [0] * size, size // 2, 0, 0
    k, r, want, seen = 3, "", 3, 0
    table = [[None if TM[s][3 * x:3 * x + 3] == "---" else
              (int(TM[s][3 * x]), 1 if TM[s][3 * x + 1] == "R" else -1, ord(TM[s][3 * x + 2]) - 65) for x in (0, 1)]
             for s in range(6)]
    while n < tmax:
        cells[p], d, q = table[q][cells[p]]
        p += d
        n += 1
        if n == want:
            assert q == 3 and cells[p:p + len(r) + 3] == [int(x) for x in r + "000"]
            assert cells[p - k - 3:p] == [0] * 3 + [1] * k
            seen += 1
            k, r, m = move(k, r)
            r = r.rstrip("0")
            want += m
    print(f"{seen} moves from blank tape agree with the plain run, tape and step, up to step {n:,}")


def check_small(cells, kmax):
    halts = grown = other = 0
    for size in range(cells + 1):
        for w in itertools.product("01", repeat=size):
            if w and w[-1] == "0":
                continue
            for k0 in range(kmax + 1):
                k, r = k0, "".join(w)
                for _ in range(1000):
                    k, r, _n = move(k, r)
                    if k is None or len(r) > 150:
                        break
                    r = r.rstrip("0")
                halts += k is None
                grown += k is not None and len(r) > 150
                other += k is not None and len(r) <= 150
    print(f"{halts + grown + other} starts: {halts} halt, {grown} grow past 150 cells, {other} neither within 1,000 moves")


if __name__ == "__main__":
    if sys.argv[1] == "random":
        check_random(int(sys.argv[2]))
    elif sys.argv[1] == "small":
        check_small(int(sys.argv[2]), int(sys.argv[3]))
    else:
        check_run(int(float(sys.argv[2])))
