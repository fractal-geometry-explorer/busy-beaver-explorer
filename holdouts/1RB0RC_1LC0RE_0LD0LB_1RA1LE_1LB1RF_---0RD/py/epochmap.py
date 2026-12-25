"""Whole epochs at once: from the right word at the start of an epoch to the tape at its end (lean/Epoch.lean), then the reset.

At the start of an epoch the frame is `V | 0 R`, V a small binary number (2 in the real run).  R splits into digits (form, k); the digits give the number of times the
register is increased and the left word at the end of the epoch in closed form.  The reset is run cell by cell, with the jumps of
linkprog.py where a carry runs back into the right word.

It needs only the word, where linkprog.py makes many small jumps inside each epoch.

usage (from the repository root):
  python3 holdouts/1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD/py/epochmap.py check
      compare the left words at arrivals 8 to 22 with those of linkprog.py, which passes the epochs in many small jumps (seconds)
  python3 .../epochmap.py run N
      up to arrival N: length of the right word, its ordered end, the register (N = 30: seconds; N = 33: some minutes)
  python3 .../epochmap.py damage TRIALS SEED
      random words in front of an ordered end: how many of its 1s are lost in one epoch, and how often an arrival is bad
"""
import random
import re
import sys
from collections import Counter

from linkprog import P, power, program

# the right word after arrival 7 (register 2)
START = ("001111111111111111111111111001011100110011100000000"
         "000000010000000000000000000000000000000000000001000")
STEP = [P.get((i // 2, i % 2)) for i in range(12)]


def digits(s):
    """The digits (k, form) of a right word, as in lean/Epoch.lean; None if it ends inside a digit."""
    i, out = 0, []
    while i < len(s):
        form, skip = {"00": (0, 2), "01": (1, 2)}[s[i:i + 2]] if len(s) > i + 2 else (None, 0)
        if form is None:
            return None
        if s[i + 2] == "0":
            form, skip = form + 2, 3
        j = i + skip
        while j < len(s) and s[j] == "1":
            j += 1
        out.append((j - i - skip - (form < 2), form))
        i = j
    return out


def end(ds):
    """(time, the digits written on the left): `time` and `out` of lean/Epoch.lean."""
    t, left = ds[-1][1] + 1, []
    for k, form in reversed(ds[:-1]):
        if k == 0:
            left.append("1X")
            t = 4 * (t - 1) + 1 + form
        else:
            e = k - 1
            left.append("1" + (bin((t - 1) % (1 << e))[2:].zfill(e) if e else "") + "0X")
            t = 2 * ((t - 1) >> e) + 1 + form
    return t, "".join(reversed(left))


def epoch(R, V=2, most=10 ** 7):
    """(next right word or how the run ends, register at the end, left cells at the arrival, next register)."""
    ds = digits(R)
    if ds is None:
        return "cut", 0, None, 0
    t, left = end(ds)
    V += t
    l = [x for c in bin(V)[2:] + "0X" + left for x in ([0, 1, 0, 1] if c == "X" else [int(c)] * 2)]
    r, q, seen = [1] * (2 * ds[-1][0] + 3) + [0, 0], 3, None
    for _ in range(most):
        if not r:
            if q != 3 or l[-5:] != [1, 1, 0, 1, 0]:
                return "bad", V, l, 0
            if seen:
                return "arrival inside a reset", V, l, 0
            seen = l[:]
            l[-5:] = [1, 0, 1, 0]
            r, q = [1, 0, 1, 1], 2
            continue
        if q == 3 and seen and r[-4:] == [0, 1, 0, 0] and len(l) < 24 and l[::2] == l[1::2] and any(l[:-2]):
            return "".join(map(str, r[-6:0:-2])), V, seen, int("".join(map(str, l[::2])), 2)
        if q == 3 and seen and r[-4:] == [0, 1, 0, 0] and len(r) > 8 and l[-12:] == [0] * 12:
            w, v, i = 0, 0, len(l)
            while i >= 2 and l[i - 1] == l[i - 2]:
                v, w, i = v | l[i - 1] << w, w + 1, i - 2
            n, m = (1 << w) - 1 - v, 8 * w + 64
            while i > 0 and n >= 6:                         # a prefix of the right word is enough if no digit meets its end
                s = "".join(map(str, r[-6:0:-2][:m]))
                kind, x = power(s, n)
                if kind == "ok" or 2 * m >= len(r):
                    break
                m *= 2
            if i > 0 and n >= 6 and kind == "end":
                n = x - 1
                x = power(s, n)[1]
            if i > 0 and n >= 6:
                l[i:] = [b for z in range(w - 1, -1, -1) for b in [(v + n) >> z & 1] * 2]
                r[-4 - 2 * len(x):] = [c for b in reversed(x) for c in (int(b), 1)] + [0, 1, 0, 0]
                continue
        k = STEP[2 * q + r.pop()]
        if k is None:
            return "halt", V, seen, 0
        a, right, q = k
        if right:
            l.append(a)
        else:
            y = l.pop() if l else 0
            r += [a, y]
    return "open", V, seen, 0


def ordered(s):
    """The end of the word made of blocks 0^(3j) 1, and the final 000."""
    m = re.search(r"(?:(?:000)+1)*000$", s)
    return m.group() if m else ""


def cells(l):
    return "".join(map(str, l)).lstrip("0")


def main(a):
    if a == ["check"]:
        seen, R, v = program(22)[2], START, 2
        for i, _, l in seen[7:]:
            R, _, m, v = epoch(R, v)
            assert cells(l[::-1]) == cells(m), i
        print(f"arrivals 8 to {i}: the left words agree ({len(l)} cells at the last)")
    elif a[:1] == ["run"] and len(a) == 2:
        R, v = START, 2
        for i in range(8, int(a[1]) + 1):
            o = ordered(R)
            S, V, _, v = epoch(R, v)
            print(f"epoch to arrival {i}: right word {len(R)}, ordered end {len(o)} with {o.count('1')} ones "
                  f"({sum(len(x) > 5 for x in o.split('1')[:-1])} after six or more 0s), register 2^{V.bit_length() - 1}", flush=True)
            if S.strip("01"):
                sys.exit(S)
            R = S
    elif a[:1] == ["damage"] and len(a) == 3:
        random.seed(int(a[2]))
        lost, ends = Counter(), Counter()
        for _ in range(int(a[1])):
            R = ("0" + "".join(random.choice("0011") for _ in range(random.randint(0, 30))) + random.choice(["11", "1"])
                 + "".join("000" * random.choice([1, 1, 2, 3]) + "1" for _ in range(random.randint(3, 12))) + "000")
            v = 2
            for _ in range(4):
                S, _, _, v = epoch(R, v, most=60000)
                if S.strip("01"):
                    ends[S] += 1
                    break
                x, y = ordered(R), ordered(S)
                n = next((n for n in range(min(len(x), len(y))) if x[-1 - n] != y[-1 - n]), min(len(x), len(y)))
                lost[x[:len(x) - n].count("1")] += 1
                R = S
        print("ones of the ordered end lost in one epoch:", dict(sorted(lost.items())))
        print("runs cut short:", dict(ends))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
