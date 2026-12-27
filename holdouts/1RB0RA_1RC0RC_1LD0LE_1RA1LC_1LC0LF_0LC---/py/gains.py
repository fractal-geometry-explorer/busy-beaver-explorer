"""Non-halting from one number per round: the gains.  README, "Eight gains in every round are enough".

A gain is a K or Q whose left neighbour answers B in the round.  For a word w and its next word: the floor of w is the lowest height of
its path behind the leading Vs and in front of its last V.  The last fall is the part behind the last V.

usage: python3 gains.py run ROUNDS [START]        gains, floor and last fall along the run (START = A, B, C or E: the four machines)
       python3 gains.py check SECONDS SEED        the steps of the argument on random words
       python3 gains.py search ROUND LETTERS SECONDS SEED   look for a start word with few gains in the given round
       python3 gains.py ages ROUNDS               gains along the run by the age of the part of the word they lie in
       python3 gains.py drop A ROUNDS             how far the path falls on the cells of the start word V^A VQV K^(A+1), round by round
"""
import itertools
import random
import sys
import time

from roundmap import first_round, formulas
from weights import weights


def one_round(w):
    """The next word and, for every token of w followed by eight Ks, whether it gains (none does behind the third K)."""
    padded = w + "K" * 8
    _, modes, _, new = formulas(padded)
    return new, [t != "V" and i + 1 < len(modes) and modes[i + 1] == "B" for i, t in enumerate(padded)]


def floor(w):
    last, height, lowest = w.rfind("V"), 0, None
    for i, t in enumerate(w[:last]):
        height += 1 if t == "V" else -1
        if t != "V":
            lowest = height if lowest is None else min(lowest, height)
    return last + 1 if lowest is None else lowest


def last_fall(w, new, gain):
    """(height behind the token, gains in front of it) for the tokens from the last V of w to the last V of the next word."""
    last = w.rfind("V")
    height, gains = 2 * w.count("V") - last - 1, sum(gain[:last + 1])
    cell, end = cells(w[:last + 1]), cells(new[:new.rfind("V") + 1]) - 3
    places, i = [], last + 1
    while cell < end:
        height -= 1
        places.append((height, gains))
        gains += gain[i]
        cell, i = cell + 2, i + 1
    return places


def closed(w):
    """w with Ks behind it until its path is at height 0."""
    return w + "K" * max(0, 2 * w.count("V") - len(w))


def run(rounds, start):
    w = "VKQ" if start == "A" else first_round(start)[1]
    for r in range(rounds + 1):
        new, gain = one_round(closed(w))
        places = last_fall(closed(w), new, gain)
        print("round %2d: %6d tokens, %5d gains, floor %3d, last fall %s" % (
            r, len(w), sum(gain), floor(w), "never below %d with its gains" % min(h + 3 * c for h, c in places) if places else "without a new V"))
        w = new


def random_word(rng):
    while True:
        front = rng.randrange(3, 18)
        w = "V" * front + "".join(rng.choice("VVKQ") for _ in range(rng.randrange(60)))
        height, lowest = 0, 1
        for t in w:
            height += 1 if t == "V" else -1
            lowest = min(lowest, height)
        if lowest > 0:
            kind = rng.choice(("K", "Q", "KQ"))
            return w + "".join(rng.choice(kind) for _ in range(height))


def check(seconds, seed):
    rng, stop, rounds, enough = random.Random(seed), time.time() + seconds, 0, 0
    while time.time() < stop:
        w = random_word(rng)
        for _ in range(6):
            w = closed(w)
            if weights(w)[w.rfind("V")] >= 16 / 13:
                break
            new, gain = one_round(w)                         # defined: the weight is below 16/13
            total, places = sum(gain), last_fall(w, new, gain)
            assert not any(a and b for a, b in zip(gain, gain[1:])), "two gains in a row"
            assert all(h >= -3 and c >= total - (h + 4) // 2 for h, c in places), w
            low = min([h + 3 * c for h, c in places], default=10 ** 9)
            assert floor(new) >= min(floor(w), low), w
            if total >= 8:
                assert low >= 12, w
                enough += 1
            rounds, w = rounds + 1, new
    print("%d rounds, %d of them with 8 gains or more: every step holds" % (rounds, enough))


def gains_in_round(w, r):
    for k in range(r + 1):
        w = closed(w)
        try:
            new, gain = one_round(w)
        except AssertionError:
            return None
        if new is None or len(new) > 5000:
            return None
        if k == r:
            return sum(gain)
        w = new


def search(r, letters, seconds, seed):
    rng, stop, best, tried = random.Random(seed), time.time() + seconds, None, 0

    def finish(x):
        height = 0
        for t in x:
            height += 1 if t == "V" else -1
            if height < 0:
                return None
        return x + rng.choice("KQ") * height

    while time.time() < stop:
        w, value, idle = random_word(rng)[:letters], None, 0
        w = finish(w.rstrip("KQ") or "V")
        while idle < 300 and time.time() < stop:
            i = rng.randrange(1, len(w) + 1)
            j = min(len(w), i + rng.choice((1, 2, 3, 5, 9)))
            new = rng.choice((w[:i] + rng.choice("VKQ") + w[i + 1:], w[:i] + w[j:], w[:j] + w[i:j] + w[j:], "V" + w,
                              w[:i] + "".join(rng.choice("VKQ") for _ in range(rng.choice((1, 2, 3, 6)))) + w[i:]))
            new = finish(new.rstrip(rng.choice(("", "KQ"))))
            if not new or len(new) > letters:
                continue
            found = gains_in_round(new, r)
            tried += 1
            idle += 1
            if found is not None and (value is None or found <= value):
                idle = idle if found == value else 0
                w, value = new, found
                if best is None or (value, len(w)) < best[:2]:
                    best = (value, len(w), w)
    print("round %d, %d words tried: at least %s gains, for example from %s" % (r, tried, best[0], best[2]))


def cells(w):
    return sum(4 if t == "V" else 2 for t in w)


def ages(rounds):
    """Part 0 of a round word is what lies behind the last V of the word before, part 1 what lay there one round ago, and so on."""
    w, ends = "VKQ", []                                      # ends: places of the last Vs, first cell of the present word = 0
    for r in range(rounds + 1):
        w = closed(w)
        new, gain = one_round(w)
        counts, cell = [0] * (len(ends) + 1), 0
        for i, g in enumerate(gain):
            cell += cells(w[i]) if i < len(w) else 2
            if g:
                counts[sum(cell <= e for e in ends)] += 1
        print("round %2d: %s" % (r, " ".join(map(str, counts))))
        ends = [e + 3 for e in ends] + [cells(w[:w.rfind("V") + 1]) + 3]
        w = new


def drop(a, rounds):
    w = closed("V" * a + "VQV")
    end = cells(w)
    for r in range(rounds + 1):
        cell = height = top = fall = 0
        for t in w:
            cell += cells(t)
            if cell > end:
                break
            height += 1 if t == "V" else -1
            top = max(top, height)
            fall = max(fall, top - height)
        runs = max(len(list(g)) for t, g in itertools.groupby(w[:w.rfind("V")]) if t != "V")
        print("round %2d: falls by %d, height %d at the end of the start word, longest run of one closer in front of the last V %d" % (r, fall, height, runs))
        w = closed(one_round(w)[0])
        end += 3


if __name__ == "__main__":
    a = sys.argv[1:]
    if len(a) in (2, 3) and a[0] == "run":
        run(int(a[1]), a[2] if len(a) == 3 else "A")
    elif len(a) == 3 and a[0] == "check":
        check(float(a[1]), int(a[2]))
    elif len(a) == 5 and a[0] == "search":
        search(int(a[1]), int(a[2]), float(a[3]), int(a[4]))
    elif len(a) == 2 and a[0] == "ages":
        ages(int(a[1]))
    elif len(a) == 3 and a[0] == "drop":
        drop(int(a[1]), int(a[2]))
    else:
        sys.exit(__doc__)
