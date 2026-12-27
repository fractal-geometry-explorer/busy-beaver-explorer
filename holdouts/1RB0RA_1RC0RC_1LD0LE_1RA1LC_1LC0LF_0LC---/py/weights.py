"""The weight of a round word: a bound for the calls that a round loses, and how the weight falls round after round.

Read a word as a path (V up, K or Q down).  A K directly behind a V that directly follows a K or Q is free: it loses
nothing.  Every other K or Q weighs 2^-h, h being the height behind it.  The README shows by hand that a round loses at
most 13/16 of the weight W in front of the last V (as a part of all calls), so the round is defined if W < 16/13.

usage: python3 weights.py lemma WORDS SEED   the bound on random words
       python3 weights.py run ROUNDS         the weight along the run from VKQ
       python3 weights.py prefix K [WORD..]  the largest weight in front of a cell after K rounds, divided by the weight
                                             in front of the same cell now + 2^-a (a = number of leading V)
       python3 weights.py lowend H X N WORDS SEED < LIST    real words against the list of `lowend H X N G list`
"""
import random
import sys
from fractions import Fraction

from roundmap import formulas


def is_free(w, i):
    return w[i] == "K" and i >= 2 and w[i - 1] == "V" and w[i - 2] != "V"


def weights(w):
    """The total weight in front of every token and behind the last one."""
    total, h, sums = Fraction(0), 0, [Fraction(0)]
    for i, t in enumerate(w):
        h += 1 if t == "V" else -1
        if t != "V" and not is_free(w, i):
            total += Fraction(1, 2) ** h
        sums.append(total)
    return sums


def state_at(w, i, x_units, modes, calls):
    """x, n (doubled if the token answers B) at token i, and the gains in front of it."""
    gains = sum(w[j] != "V" and modes[j + 1] == "B" for j in range(i))
    return x_units[i], calls[i] * (2 if modes[i] == "B" else 1), gains


def random_word(rng, length, up):
    h, w = 0, ""
    for _ in range(length):
        t = "V" if h == 0 or rng.random() < up else rng.choice("KQ")
        h += 1 if t == "V" else -1
        w += t
    return w, h


def lemma(count, seed):
    rng = random.Random(seed)
    worst, undefined, lightest = 0, 0, None
    for _ in range(count):
        w, _ = random_word(rng, rng.randrange(3, 30), rng.choice((0.5, 0.6)))
        last = w.rfind("V")
        weight = weights(w)[last]
        try:
            x_units, modes, calls, _ = formulas(w)
        except AssertionError:
            undefined += 1
            lightest = weight if lightest is None else min(lightest, weight)
            continue
        _, n, gains = state_at(w, last, x_units, modes, calls)
        height = sum(1 if t == "V" else -1 for t in w[:last])
        loss = 1 - Fraction(n, 2 ** (1 + height + 3 * gains))
        assert loss <= weight * Fraction(13, 16), w
        if weight:
            worst = max(worst, loss / weight)
    assert lightest is None or lightest >= Fraction(16, 13)
    print("%d words: the largest loss is %.4f of the weight; %d words without a next one, the lightest weighs %.4f"
          % (count, worst, undefined, lightest or 0))


def run(rounds):
    w = "VKQ"
    for r in range(rounds + 1):
        print("round %2d: %5d tokens, weight in front of the last V %.3g" % (r, len(w), weights(w)[w.rfind("V")]))
        w = formulas(w)[3]


def weight_at_cells(w, start):
    """(end cell of the token, weight up to it) for every token; the word starts at cell `start`."""
    cells = []
    for t, s in zip(w, weights(w)[1:]):
        start += 4 if t == "V" else 2
        cells.append((start, s))
    return cells


def prefix_ratio(w, k):
    climb = len(w) - len(w.lstrip("V"))
    h = sum(1 if t == "V" else -1 for t in w)
    now = weight_at_cells(w, 0)
    later = w + "Q" * h
    for _ in range(k):
        later = formulas(later)[3]
    later = weight_at_cells(later, -3 * k)          # every round writes three cells in front
    best = 0
    for cell, s in now:
        after = max((t for c, t in later if c <= cell), default=Fraction(0))
        best = max(best, after / (s + Fraction(1, 2 ** climb)))
    return best


# the worst words that a longer search (simulated annealing) found, by number of rounds
HEAVY = {4: ["VK"], 5: ["VVVKQVKKVKVV"], 6: ["VKVKVVKVV"], 8: ["VVVVVKQVQKKVVQV"]}


def prefix(k, words):
    for w in words or HEAVY.get(k, []):
        print("%d rounds: ratio %.4f  %s" % (k, prefix_ratio(w, k), w))


def low_end(w, height):
    h = 0
    for i in range(len(w) - 1, -1, -1):
        h += -1 if w[i] == "V" else 1
        if h == height:
            return i
    return None


def lowend(height, off_x, short_n, count, seed):
    forms = {line.strip() for line in sys.stdin if line[:1] in "VKQ" and " " not in line.strip()}
    rng = random.Random(seed)
    inside = outside = 0
    seen = set()
    for _ in range(count):
        climb = rng.randrange(3, 12)
        w, h = random_word(rng, rng.randrange(0, 30), 0.6)
        w = "V" * climb + w + "".join(rng.choice("KQ") for _ in range(h + climb))
        for _ in range(8):
            i = low_end(w, height)
            try:
                x_units, modes, calls, new = formulas(w)
            except AssertionError:
                break
            if i is None or len(new) > 400:
                break
            new += "K" * sum(1 if t == "V" else -1 for t in new)     # the zeros behind the word are tokens K
            x, n, gains = state_at(w, i, x_units, modes, calls)
            full = 2 ** (height + 1 + 3 * gains)
            j = low_end(new, height)
            if w[i:] in forms and abs(x - 2 ** height) <= off_x and full - short_n * 8 ** gains <= n and j is not None:
                assert n <= full and new[j:] in forms, (w, new)
                inside += 1
                seen.add(new[j:])
            else:
                outside += 1
            w = new
    print("%d rounds inside the bounds, each time the next low end is in the list of %d (%d different ones seen); "
          "%d rounds outside the bounds" % (inside, len(forms), len(seen), outside))


def main():
    a = sys.argv[1:]
    if a[:1] == ["lemma"]:
        lemma(int(a[1]), int(a[2]))
    elif a[:1] == ["run"]:
        run(int(a[1]))
    elif a[:1] == ["prefix"]:
        prefix(int(a[1]), a[2:])
    elif a[:1] == ["lowend"]:
        lowend(*map(int, a[1:6]))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
