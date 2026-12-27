"""How low does the path of a round word come back, r rounds after an arbitrary start word?

The floor of a word is the lowest height of its path (V up, K or Q down) between the leading Vs and the last V.  The
last fall, a run of K and Q at the end, does not count.  Rules: `formulas` of roundmap.py.

usage: python3 floor.py all L ROUNDS                every start word of 1 to L tokens that never goes below height 0
       python3 floor.py random SECONDS ROUNDS SEED  V^h x^n s with random parts, up to a few hundred tokens
"""
import itertools
import random
import sys
import time

from roundmap import formulas


def floor(w):
    first, last = len(w) - len(w.lstrip("V")), w.rfind("V")
    h, low = 0, None
    for i, c in enumerate(w[:last]):
        h += 1 if c == "V" else -1
        if i >= first and (low is None or h < low):
            low = h
    return low


def prefixes(length):
    """Words of the given length whose path never goes below 0."""
    def go(w, h):
        if len(w) == length:
            yield w
            return
        yield from go(w + "V", h + 1)
        if h:
            yield from go(w + "K", h - 1)
            yield from go(w + "Q", h - 1)
    return go("", 0)


def balanced(rng, n):
    w, h = "", 0
    for i in range(n):
        up = h == 0 or (h < n - i and rng.random() < .5)
        w += "V" if up else rng.choice("KQ")
        h += 1 if up else -1
    return w


def random_words(seconds, seed):
    rng, end = random.Random(seed), time.time() + seconds
    while time.time() < end:
        h = rng.randrange(1, 6)
        x = balanced(rng, 2 * rng.randrange(1, 9))
        yield "V" * h + x * rng.randrange(1, 3 * 2 ** h // 2 + 2) + balanced(rng, 2 * rng.randrange(6))


def main():
    if sys.argv[1] == "all":
        words = itertools.chain.from_iterable(prefixes(n) for n in range(1, int(sys.argv[2]) + 1))
    else:
        words = random_words(float(sys.argv[2]), int(sys.argv[4]))
    rounds = int(sys.argv[3])
    lowest = [(None, "")] * (rounds + 1)
    count = 0
    stopped = {}
    for start in words:
        count += 1
        w = start
        for r in range(rounds + 1):
            f = floor(w)
            if f is not None and (lowest[r][0] is None or f < lowest[r][0]):
                lowest[r] = f, start
            if r == rounds or len(w) > 1500:
                break
            try:
                w = formulas(w)[3]
            except AssertionError:                           # a V gets no call
                w = None
            if w is None:
                stopped[r] = stopped.get(r, 0) + 1
                break
    print(count, "start words; no next word after round:", dict(sorted(stopped.items())))
    for r, (f, start) in enumerate(lowest):
        print("round", r, "lowest floor", f, "from", start[:60])


if __name__ == "__main__":
    main()
