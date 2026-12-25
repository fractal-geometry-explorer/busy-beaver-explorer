"""One excursion of 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA as a map on digit words, checked against the machine.

At the start of an excursion the tape is 1^a 0 1^(2d1+1) 0 ... 0 1^(2dn+1) 0 1 1 with the head (state B) on the blank
to its right.  The word is (a, [d1, ..., dn]).  The map is proved for every word in lean/Digits.lean (next_run); this
script compares it with the machine and samples what happens after a left record.

  python3 py/digit_map.py          compare (about 1 s)
  python3 py/digit_map.py rounds   how often a shortened round ends in a halt (about 1 min)
"""
import collections
import itertools
import random
import sys

M = "1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA"
TR = {}
for i, part in enumerate(M.split("_")):
    for b in (0, 1):
        t = part[3 * b:3 * b + 3]
        TR["ABCDEF"[i], b] = None if t == "---" else (int(t[0]), 1 if t[1] == "R" else -1, t[2])


def G(c, y):
    out = []
    for b in y:
        if b == 1:
            c += 2
        else:
            out += [c] + [0] * (b - 2)
            c = 2
    return out + [c]


def step(a, d):
    """The word one excursion later; "halt"; or None (even leftmost block, no 0, last digit not 2: not covered)."""
    i = len(d) - 1
    while i >= 0 and d[i]:
        i -= 1
    y = d[i + 1:]
    if i >= 1 and d[i - 1]:
        return a, d[:i - 1] + [d[i - 1] - 1, 0] + G(1, y)
    if i >= 2:
        return a, d[:i - 2] + [d[i - 2] + 1] + G(1, y)
    if i == 1:
        return a + 2, G(1, y)
    if i == 0:
        return (2, G(1, y)) if a == 1 else (1, G(1, y)) if a == 2 else (a - 2, [0] + G(1, y))
    if a == 1:
        return "halt"
    if a == 3:
        g = G(1, y)
        return 2 * g[0] + 6, g[1:]
    if a % 2:
        return 4, [0] * ((a - 5) // 2) + G(2, y)
    if not y or y[-1] != 2:
        return None
    return 4, [0] * (a // 2 - 1) + [x for b in y[:-1] for x in [1] + [0] * (b - 1)] + [2, 1, 0]


def words(tape, state, p, steps):
    """The words at the starts of excursions, with the step number; ends with ("halt", step) at a halt."""
    t = dict(enumerate(tape))
    top = max(p, len(tape) - 1)
    for k in range(steps):
        r = TR[state, t.get(p, 0)]
        if r is None:
            yield "halt", k
            return
        t[p], move, state = r
        p += move
        if p > top:
            top = p
            if state == "B":
                low = min(i for i in t if t[i])
                b = [len(x) for x in "".join(str(t.get(i, 0)) for i in range(low, p)).split("0")]
                if len(b) > 1 and b[-1] == 2 and all(x % 2 for x in b[1:-1]):
                    yield (b[0], [x // 2 for x in b[1:-1]]), k + 1


def compare():
    n = halts = skipped = 0
    for a in range(1, 8):
        for size in range(6):
            for d in itertools.product(range(4), repeat=size):
                d = list(d)
                want = step(a, d)
                if want is None:
                    skipped += 1
                    continue
                tape = [1] * a + [0] + [c for x in d for c in [1] * (2 * x + 1) + [0]] + [1, 1]
                got = next(words(tape, "B", len(tape), 10 ** 6))[0]
                assert got == want, (a, d, got, want)
                n += 1
                halts += got == "halt"
    print(n, "words agree with the machine,", halts, "of them halt;", skipped, "not covered by the map")
    w, m = None, 0
    for v, k in words([], "A", 0, 3_000_000):
        if k < 29520:
            continue
        if w is None:
            print("step", k, "word", v[0], "".join(map(str, v[1])))
        else:
            assert step(*w) == v, k
            m += 1
        w = v
    print("the run from blank tape agrees for", m, "excursions, to step", k)


def rounds(samples=250, seed=5):
    """A round starts after a left record and ends at the next one or at a halt.  Rounds of the real run are far too long
    to follow, so the word after each record is cut to its first 6 to 14 digits and 6 to 9 copies of `1 0`."""
    rnd = random.Random(seed)
    ends = collections.Counter()
    for _ in range(samples):
        core = [rnd.choice([1, 1, 1, 2, 2, 3, 4, 5]) for _ in range(rnd.randint(1, 6))]
        code = [x for b in core for x in [1] + [0] * (b - 1)][:rnd.randint(6, 14)]
        a, d = 4, [0] + code + [1, 0] * rnd.randint(6, 9) + [2, 1, 0]
        for e in range(400_000):
            # digits 2 at the right end never change: G takes 2^m to 2^m
            while d and d[-1] == 2:
                d.pop()
            if d and 0 not in d or not d:
                ends["halt" if a == 1 else "record, even block" if a % 2 == 0 else "record, odd block"] += 1
                break
            a, d = step(a, d)
        else:
            ends["not finished"] += 1
    print(samples, "shortened rounds:", dict(ends))


if __name__ == "__main__":
    rounds() if sys.argv[1:] == ["rounds"] else compare()
