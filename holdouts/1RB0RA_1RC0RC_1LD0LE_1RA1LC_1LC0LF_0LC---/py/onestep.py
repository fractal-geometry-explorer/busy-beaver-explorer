"""The weight in front of a cell does not grow in a round, up to a term at that cell: a complete search.

Weights are those of weights.py, except that a free K also counts, half: here it weighs 2^-h / 2.  Take a place in a round word where its path is at height h, and the same cell in the
next word.  Let W be the weight in front of it now and W' the weight in front of it one round later.  Then
W' <= W + 2 * 2^-h, for words of every length.

Proof by computer.  Read the word from the head.  The registers are x = 2^h - 1 + d and n = 2^E - f (n doubled if the
token answers B); d and f start at 0 and only their lowest bits are kept, at most BITS each.  A missing bit may be 0 or 1, so
the automaton allows more than the machine does.  Further parts of a state: the mode the next token has to answer, the cells
that are not yet a token of the next word, how far the new path is above the old one (at most HIGH, which can only make
W' larger), and the last two tokens of both words, which tell if a K is free.  For each state the least possible value of
(W - W') 2^h is computed, exactly.  It is never below -2.

usage: python3 onestep.py prove            all states, a few seconds
       python3 onestep.py check WORDS SEED the bound on random words, computed with roundmap.py
"""
import random
import sys
from collections import deque
from fractions import Fraction

from weights import is_free, random_word
from roundmap import formulas

BITS, HIGH = 2, 4
CAP = Fraction(64)          # larger values are lowered to this one, which is on the safe side


def low(known, value):
    known = min(known, BITS)
    return known, value % 2 ** known


def read_cells(left_over, cells):
    """New tokens from the cells, and the cells that remain; None if the cells do not decode."""
    c, tokens = left_over + cells, ""
    while len(c) > 1:
        if c[0] and c[1]:
            if any(c[2:4]):
                return None
            if len(c) < 4:
                break
            tokens, c = tokens + "V", c[4:]
        elif c[1]:
            return None
        else:
            tokens, c = tokens + ("Q" if c[0] else "K"), c[2:]
    return tokens, c


def register_steps(d, f, mode, t):
    """All (d, f, mode of the left neighbour, cells written) that a token t of this mode can give."""
    for odd_d in (0, 1):
        if d[0] and d[1] % 2 != odd_d or t == "V" and not d[0] and odd_d:
            continue
        value = d[1] if d[0] else odd_d
        if t == "V":
            new_d, acts = low(d[0] + 1, 2 * value), "V"
        elif t == "K":
            new_d, acts = low(max(d[0] - 1, 0), (value + odd_d) // 2), "QK"[odd_d]     # x is even exactly if d is odd
        else:
            new_d, acts = low(max(d[0] - 1, 0), (value - odd_d) // 2 + 1), "KQ"[odd_d]
        for left in "AB":
            if mode != ("B" if acts == "Q" and left == "A" else "A"):
                continue
            for odd_f in (0, 1):                     # n is odd exactly if f is odd
                if f[0] and f[1] % 2 != odd_f:
                    continue
                known, v = f[0], f[1] if f[0] else odd_f
                if acts == "V" and left == "A":
                    yield new_d, low(known + 1, 2 * v), left, (0, 1, 1, 0)
                elif acts == "V":
                    yield new_d, low(max(known, 1), v + 1 - odd_f), left, (0, 1 - odd_f, 0, 1)
                elif left == "B":
                    yield new_d, low(known + 1, 2 * v + (2 if acts == "K" else 1)), left, (0, 1)
                elif acts == "K":
                    yield new_d, low(max(known - 1, 0), (v + odd_f) // 2), left, (0, odd_f)
                else:
                    yield new_d, f, left, (1, 0)


def add_token(last_two, t):
    """The next pair of last tokens, and the weight of t in units of 2^-(height behind it)."""
    word = last_two + t
    return word[-2:], Fraction(0) if t == "V" else Fraction(1, 2) if is_free(word, len(word) - 1) else Fraction(1)


def weight_at_cells(w, cell):
    """(end cell of the token, height behind it, weight up to it) for every token; the word starts at this cell."""
    last_two, height, total, places = "", 0, Fraction(0), []
    for t in w:
        last_two, weight = add_token(last_two, t)
        height += 1 if t == "V" else -1
        cell += 4 if t == "V" else 2
        total += weight / Fraction(2) ** height
        places.append((cell, height, total))
    return places


def steps(state, t):
    d, f, mode, left_over, above, old, new = state
    for new_d, new_f, left, cells in register_steps(d, f, mode, t):
        r = read_cells(left_over, cells)
        if r is None:
            continue
        next_old, weight = add_token(old, t)
        gain, next_new, up = weight, new, above + (-1 if t == "V" else 1)
        for u in r[0]:
            up += 1 if u == "V" else -1
            next_new, weight = add_token(next_new, u)
            gain -= weight / Fraction(2) ** min(up, HIGH)
        yield (new_d, new_f, left, r[1], min(up, HIGH), next_old, next_new), gain


def prove():
    # behind the first token V; the mode of the second is guessed
    exact = low(BITS, 0)
    first = [s for mode in "AB" for s, _ in steps((exact, exact, mode, (1, 1, 0), 0, "", ""), "V")]
    least = {s: Fraction(0) for s in first}
    todo = deque(first)
    while todo:
        s = todo.popleft()
        for t in "VKQ":
            for s2, gain in steps(s, t):
                value = min(CAP, least[s] * (2 if t == "V" else Fraction(1, 2)) + gain)
                if value < -2:
                    sys.exit("fails: %s, token %s, value %s" % (s, t, value))
                if s2 not in least or value < least[s2]:
                    least[s2] = value
                    todo.append(s2)
    # the finished table is a proof by itself: check it once more, edge by edge
    edges = 0
    for s, value in least.items():
        assert value >= -2
        for t in "VKQ":
            for s2, gain in steps(s, t):
                assert least[s2] <= value * (2 if t == "V" else Fraction(1, 2)) + gain
                edges += 1
    print("%d states, %d steps: (W - W') 2^h is never below %s" % (len(least), edges, min(least.values())))


def check(count, seed):
    rng = random.Random(seed)
    worst, places, done = Fraction(0), 0, 0
    while done < count:
        w, h = random_word(rng, rng.randrange(5, 60), rng.choice((0.5, 0.55, 0.6)))
        try:
            new = formulas(w + "Q" * h)[3]
        except AssertionError:
            continue
        if new is None:
            continue
        done += 1
        later = weight_at_cells(new, -3)
        i, after = 0, Fraction(0)
        for cell, height, now in weight_at_cells(w, 0):
            while i < len(later) and later[i][0] <= cell:
                after = later[i][2]
                i += 1
            slack = (now - after) * 2 ** height
            assert slack >= -2, (w, cell)
            worst = min(worst, slack)
            places += 1
    print("%d words, %d places: the bound holds, the least value of (W - W') 2^h is %s" % (count, places, float(worst)))


if __name__ == "__main__":
    if sys.argv[1:] == ["prove"]:
        prove()
    elif len(sys.argv) == 4 and sys.argv[1] == "check":
        check(int(sys.argv[2]), int(sys.argv[3]))
    else:
        sys.exit(__doc__)
