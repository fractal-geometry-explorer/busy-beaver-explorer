"""The weight of a stretch of a round word over several rounds, and a limit for weights that shrink in one round.

Weights are those of weights.py: a K or Q weighs 2^-h, h being the height behind it, and a free K weighs nothing.  Here a
stretch S is a word that starts and ends at the same level and never goes below it.  It is put behind V^30 and followed by
its cells: the weight of the tokens on these cells is given in units of 2^-30, the scale of the level of S.

usage: python3 sixrounds.py follow S [ROUNDS]                  the weight on the cells of S, round by round
       python3 sixrounds.py search ROUNDS LETTERS SECONDS SEED  look for a stretch with a large weight after ROUNDS rounds
       python3 sixrounds.py oneround                           no weights by neighbours shrink by 5% in every round
"""
import random
import sys
import time
from fractions import Fraction

from roundmap import formulas
from weights import is_free

FRONT = 30


def next_word(w):
    height = sum(1 if t == "V" else -1 for t in w)
    return formulas(w + "K" * max(height, 0))[3]


def tokens_at_cells(w, cell):
    """(index, end cell, height behind it) of every token; the word starts at this cell."""
    height = 0
    for i, t in enumerate(w):
        height += 1 if t == "V" else -1
        cell += 4 if t == "V" else 2
        yield i, cell, height


def cells(s):
    return sum(4 if t == "V" else 2 for t in s)


def follow(s, rounds):
    """The weight on the cells of s after 0, 1, ... rounds.  A round writes three cells in front of the old ones."""
    w, start, result = "V" * FRONT + s, 4 * FRONT, []
    for r in range(rounds + 1):
        total = Fraction(0)
        for i, cell, height in tokens_at_cells(w, -3 * r):
            if start < cell <= start + cells(s) and w[i] != "V" and not is_free(w, i):
                total += Fraction(2) ** (FRONT - height)
        result.append(total)
        if r < rounds:
            w = next_word(w)
            if w is None:
                raise AssertionError("no next word")
    return result


def random_stretch(rng, length):
    while True:
        height, s = 0, ""
        for left in range(length, 0, -1):
            up = height == 0 or height < left and rng.random() < 0.5
            s += "V" if up else rng.choice("KQ")
            height += 1 if up else -1
        if height == 0:
            return s


def is_stretch(s):
    height = 0
    for t in s:
        height += 1 if t == "V" else -1
        if height < 0:
            return False
    return height == 0


def changed(rng, s):
    kind, i = rng.random(), rng.randrange(len(s))
    if kind < 0.3:
        return s[:i] + ("V" if s[i] == "V" else rng.choice("KQ")) + s[i + 1:]
    if kind < 0.5:
        return s[:i] + random_stretch(rng, rng.choice((2, 4, 6))) + s[i:]
    j = min(len(s), i + rng.choice((2, 4, 6, 8, 10, 20)))
    if kind < 0.7:
        return s[:i] + s[j:]
    at = j if kind < 0.85 else rng.randrange(len(s) + 1)
    return s[:at] + s[i:j] + s[at:]


def search(rounds, letters, seconds, seed):
    rng, stop, best, tried = random.Random(seed), time.time() + seconds, (Fraction(-1), ""), 0
    while time.time() < stop:
        s, value, idle = random_stretch(rng, rng.choice((8, 12, 20))), Fraction(-1), 0
        while idle < 400 and time.time() < stop:
            new = changed(rng, s)
            if not new or len(new) > letters or not is_stretch(new):
                continue
            try:
                result = follow(new, rounds)[-1]
            except AssertionError:
                continue
            tried += 1
            idle = 0 if result > value else idle + 1
            if result > value or result == value and len(new) <= len(s):
                s, value = new, result
        best = max(best, (value, s))
    print("%d stretches of at most %d letters: largest weight after %d rounds %.3f" % (tried, letters, rounds, best[0]))
    print(best[1], [round(float(x), 3) for x in follow(best[1], rounds + 2)])


# Weights by neighbours.  The kind of a K or Q: K or Q behind two or more V ("VVK", "VVQ"); behind another K or Q ("DK",
# "DQ"); the first tooth K of an alternating stretch ("F"), its later teeth ("G"); Q behind a single V ("DVQ").  Its
# weight may also depend on whether a V follows (second entry True).
def kind(w, i):
    if w[i - 1] != "V":
        return "D" + w[i], w[i + 1] == "V"
    if w[i - 2] == "V":
        return "VV" + w[i], w[i + 1] == "V"
    if w[i] == "Q":
        return "DVQ", w[i + 1] == "V"
    return "G" if w[i - 2] == "K" and w[i - 3] == "V" and w[i - 4] != "V" else "F", w[i + 1] == "V"


REPEATED = {                    # stretch: multiplier
    "VVKQ": 948, "VQVKVK": 1000, "VVVKQK": 535, "VVKQVKVK": 121, "VVKQVKVKVQ": 116,
    "VVVKVQKVKK": 110, "VVVKVQKKVKVK": 244, "VKVVVQVQQVQKVK": 200, "VKVVQVKVVQVKKVKVQKVK": 99,
    "VKVKVVQVKVKVVQVKVKVVQVKVKVVQVKVVVQVQQQKKKK": 180}


def per_copy(s):
    """How often each kind occurs in one more copy of s, in units of 2^-height, now and one round later."""
    w, found = "V" * FRONT + s * 10, []
    for copy in (7, 8):
        lo = 4 * FRONT + copy * cells(s)
        for word, start in ((w, 0), (next_word(w), -3)):
            count = {}
            for i, cell, height in tokens_at_cells(word, start):
                if lo < cell <= lo + cells(s) and word[i] != "V":
                    k = kind(word, i)
                    count[k] = count.get(k, 0) + Fraction(2) ** (FRONT - height)
            found.append(count)
    assert found[:2] == found[2:], "the copies differ"
    return found[:2]


def oneround(rho=Fraction(19, 20)):
    """For any weights that shrink, new - rho * old <= 0 for each repeated stretch.  The sum with the multipliers has no
    negative coefficient, except for the later teeth, which must weigh nothing, and a positive one at a K or Q that is
    not free.  So no such weights exist."""
    total = {}
    for s, factor in REPEATED.items():
        old, new = per_copy(s)
        for k in set(old) | set(new):
            total[k] = total.get(k, 0) + factor * (new.get(k, 0) - rho * old.get(k, 0))
    for k, value in sorted(total.items()):
        print("%-4s %-13s %10.2f" % (k[0], "before a V" if k[1] else "before K or Q", value))
    rest = {k: v for k, v in total.items() if k != ("G", True)}
    assert min(rest.values()) >= 0 and any(v > 0 for k, v in rest.items() if k[0] not in "FG")
    print("no weights of this form shrink by the factor %s in every round" % rho)


if __name__ == "__main__":
    if len(sys.argv) in (3, 4) and sys.argv[1] == "follow":
        print([float(x) for x in follow(sys.argv[2], int(sys.argv[3]) if len(sys.argv) == 4 else 8)])
    elif len(sys.argv) == 6 and sys.argv[1] == "search":
        search(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]))
    elif sys.argv[1:] == ["oneround"]:
        oneround()
    else:
        sys.exit(__doc__)
