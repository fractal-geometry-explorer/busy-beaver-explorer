"""The map of lean/Trains.lean on words of trains, checked against the machine, and run far with big numbers.

A word is a list of segments [marker, t, j] (marker T^t s^j, T = 1110, s = 10), left to right; markers m = 110110,
a = 11011110, b = 110100, o = left end.  One call of trip() is one trip of the head from a new right-end cell to the
next (`next` in Lean); era() does all trips up to and including the next reload at once.

  python3 py/train_map.py [seconds]      # both starting states: A (this holdout) and E (its same-table twin)
"""
import collections
import sys
import time

M = "1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB"
TR = {}
for i, part in enumerate(M.split("_")):
    for b in (0, 1):
        x = part[3 * b:3 * b + 3]
        TR["ABCDEF"[i], b] = None if x == "---" else (int(x[0]), 1 if x[1] == "R" else -1, x[2])
CELLS = {"m": "110110", "a": "11011110", "b": "110100", "o": ""}

# lean: gA (step 14,025 from state A), gE (step 21,931 from state E)
START = {
    "A": [["o", 5, 6], ["b", 3, 0], ["m", 1, 6], ["m", 0, 5], ["a", 1, 6], ["b", 4, 0], ["m", 1, 6], ["b", 6, 2], ["m", 0, 0]],
    "E": [["o", 10, 6], ["b", 4, 0], ["m", 1, 6], ["b", 12, 0], ["m", 12, 2], ["m", 0, 0]],
}


class Undefined(Exception):
    """The map says nothing here (dec, dec3 or split is none in Lean)."""


def dec(g):
    k = len(g) - 1
    while k >= 0:
        s = g[k]
        if s[1]:
            s[1] -= 1
            s[2] += 2
            return True
        if s[0] == "a":
            s[0] = "m"
            s[2] += 1
            return True
        if s[0] in "bo":
            return False
        k -= 1
    return False


def dec3(g):
    """Three decrements; many T's are taken at once."""
    n = 3
    while n:
        s = g[-1]
        if s[1]:
            q = min(n, s[1])
            s[1] -= q
            s[2] += 2 * q
            n -= q
        elif dec(g):
            n -= 1
        else:
            raise Undefined


def reload(g, rows):
    """g: what is left of the b that was hit; rows: plain rows from that b to the right end.  Returns 1 if the pass ends out
    of step (one more decrement is then part of the trip)."""
    k, y = "a", rows[0] - 1
    if y < 0:
        raise Undefined
    for x in rows[1:]:
        if y % 2 == 0:
            g.append([k, y // 2, 0])
            k, y = "m", x
        else:
            if x == 0:
                raise Undefined
            g.append([k, y // 2 + 1, 0])
            dec3(g)
            k, y = "b", x - 1
    g.append([k, y // 2, 0])
    if y % 2 == 0:
        g[-1][2] = 1
    else:
        if not dec(g):
            raise Undefined
        g.append(["m", 0, 0])


def trip(g):
    if dec(g):
        g[-1][2] += 1
        return
    era(g)


def era(g):
    """Every trip up to and including the next reload; returns their number."""
    rows, n, k = [], 0, len(g) - 1
    while True:
        s = g[k]
        x = s[2] + 2 * s[1]
        n += s[1]
        if s[0] == "a":
            x += 1
            n += 1
        rows.append(x)
        if s[0] == "b":
            break
        k -= 1
        if k < 0:
            raise Undefined
    rows.reverse()
    rows[-1] += n + 1
    del g[k:]
    reload(g, rows)
    return n + 1


def cells(g):
    return "".join(CELLS[k] + "1110" * t + "10" * j for k, t, j in g) + "1"


def check(s, trips):
    """Follow the machine from blank tape and compare the tape at every trip."""
    g = [x[:] for x in START[s]]
    tape, p, hi, n, done, first = collections.defaultdict(int), 0, 0, 0, 0, {"A": 14025, "E": 21931}[s]
    due = True
    while done < trips:
        if n >= first and s == "F" and p >= hi and due:
            w = cells(g)
            now = "".join(str(tape[i]) for i in range(p - len(w), p))
            if now == w and not any(tape[i] for i in range(p, p + 4)) and tape[p - len(w) - 1] == 0:
                done += 1
                trip(g)
        t = TR[s, tape[p]]
        assert t, "halt"
        tape[p], d, s = t
        p += d
        due = p > hi or due and p == hi
        hi = max(hi, p)
        n += 1
        assert n < 4 * 10**6, ("the machine never shows the next word", done, g)
    return n


def far(s, seconds):
    g = [x[:] for x in START[s]]
    h = [x[:] for x in START[s]]
    # era() against single trips
    n = 0
    for _ in range(12):
        k = era(g)
        n += k
        for _ in range(k):
            trip(h)
        assert g == h
    t0, eras = time.time(), 12
    while time.time() - t0 < seconds:
        n += era(g)
        eras += 1
    print("start", s, "|", eras, "reloads,", int(n.bit_length() * .30103), "digits of trips, map always defined;",
          "the last three trains now have about 2^%s cars" % [x[1].bit_length() for x in g if x[1]][-3:])


if __name__ == "__main__":
    for s in "AE":
        print("start", s, "| map and machine agree for 700 trips,", check(s, 700), "steps")
    for s in "AE":
        far(s, float(sys.argv[1]) if len(sys.argv) > 1 else 20)
