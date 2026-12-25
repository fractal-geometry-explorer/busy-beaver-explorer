"""Whole epochs at once: from the right word at the start of an epoch to the one at the start of the next (lean/Epoch.lean,
lean/Reset.lean; `epoch` here is `epoch` there).

At the start of an epoch the frame is `e | 0 r` (left word empty).  r is m ones and then a word that splits into digits (k, form).  The
digits give the left word at the end of the epoch in closed form, and the reset rewrites it from right to left by six rules.

usage (from the repository root):
  python3 holdouts/1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD/py/epochmap.py check
      compare the left words at arrivals 1 to 22 with those of linkprog.py, which follows the cells with many small jumps (seconds)
  python3 .../epochmap.py run N
      N epochs: length of the right word, its ordered end, the number of carries so far (N = 33: seconds; N = 38: a minute)
  python3 .../epochmap.py damage TRIALS SEED
      random words in front of an ordered end: how many of its 1s are lost in one epoch, and how often the map is undefined
  python3 .../epochmap.py zones N
      epochs 10 to N: the prefix of the right word that the epoch leaves alone, the ordered end, and the active middle between them
  python3 .../epochmap.py block D Z TRIALS
      `0 0 1^D 0^Z 1` in front of a random ordered end: how many cells of the end are lost before the block has gone (worst trial)
"""
import random
import re
import sys
from collections import Counter

from linkprog import power, program

FIRST = "000"           # T after 54 steps, U after 37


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


def sigma(s):
    kind, t = power(s, 1)
    return t if kind == "ok" else None


def reset(left):
    """The sweep over the left word (`1`, `0`, `X`, far to near): state and word on the right go through `estep` of lean/Reset.lean."""
    q, w = "B", "0000"
    for e in reversed(left):
        if q == "B":
            if e == "X":
                w = "101" + w[1:]
            elif e == "0":
                q, w = "D", "0" + w
            else:
                w = "01" + w[1:] if w[0] == "0" else "0000" + w[3:]
        else:
            t = sigma(w if e == "1" else "0" + w)
            if t is None:
                return None
            q, w = ("B", "0" + t) if e == "1" else ("D", t)
    return w[1:]


def epoch(r):
    """(next r or None, carries, left word at the arrival)."""
    s = r.lstrip("1")
    ds = digits(s)
    if not ds or ds[-1][0]:
        return None, 0, None
    t, left = end(ds)
    left = bin(2 ** (len(r) - len(s)) + t - 1)[2:] + "0X" + left
    return reset(left), t, left


def ordered(s):
    """The end of the word made of blocks 0^(3j) 1, and the final 000."""
    m = re.search(r"(?:(?:000)+1)*000$", s)
    return m.group() if m else ""


def cells(left):
    """The left cells at the arrival, five steps after the end of the epoch."""
    return "".join({"0": "00", "1": "11", "X": "0101"}[c] for c in left) + "11010"


def main(a):
    if a == ["check"]:
        r = FIRST
        for i, _, l in program(22)[2]:
            r, _, left = epoch(r)
            assert "".join(map(str, l[::-1])).lstrip("0") == cells(left).lstrip("0"), i
        print(f"arrivals 1 to {i}: the left words agree ({len(l)} cells at the last)")
    elif a[:1] == ["run"] and len(a) == 2:
        r, n = FIRST, 0
        for i in range(1, int(a[1]) + 1):
            o = ordered(r)
            print(f"epoch {i}: right word {len(r)}, ordered end {len(o)} with {o.count('1')} ones "
                  f"({sum(len(x) > 5 for x in o.split('1')[:-1])} after six or more 0s)", end="", flush=True)
            r, t, _ = epoch(r)
            if r is None:
                sys.exit(": undefined")
            n += t
            print(f", carries so far 2^{n.bit_length() - 1}", flush=True)
    elif a[:1] == ["damage"] and len(a) == 3:
        random.seed(int(a[2]))
        lost, undefined = Counter(), 0
        for _ in range(int(a[1])):
            r = ("0" + "".join(random.choice("0011") for _ in range(random.randint(0, 30))) + random.choice(["11", "1"])
                 + "".join("000" * random.choice([1, 1, 2, 3]) + "1" for _ in range(random.randint(3, 12))) + "000")
            for _ in range(4):
                s = epoch(r)[0]
                if s is None:
                    undefined += 1
                    break
                x, y = ordered(r), ordered(s)
                n = next((n for n in range(min(len(x), len(y))) if x[-1 - n] != y[-1 - n]), min(len(x), len(y)))
                lost[x[:len(x) - n].count("1")] += 1
                r = s
        print("ones of the ordered end lost in one epoch:", dict(sorted(lost.items())))
        print("words on which the map became undefined:", undefined)
    elif a[:1] == ["zones"] and len(a) == 2:
        r = FIRST
        for i in range(1, int(a[1]) + 1):
            s, _, _ = epoch(r)
            if i >= 10:
                p = next(n for n, (x, y) in enumerate(zip(r + "#", s)) if x != y)
                o = len(ordered(s))
                print(f"epoch {i}: right word {len(s)}, left alone {p}, active {len(s) - p - o}, ordered {o}", flush=True)
            r = s
    elif a[:1] == ["block"] and len(a) == 4:
        d, z = int(a[1]), int(a[2])
        random.seed(d * 1000 + z)
        worst = 0
        for _ in range(int(a[3])):
            end = "".join("0" * (3 * random.choice([1, 2, 3])) + "1" for _ in range(150)) + "000"
            r, kept = "00" + "1" * d + "0" * z + "1" + end, len(end)
            for _ in range(d // 4 + 8):
                r = epoch(r)[0]
                if r is None:
                    kept = 0
                    break
                kept = min(kept, next((n for n in range(min(len(end), len(r))) if end[-1 - n] != r[-1 - n]), len(end)))
            worst = max(worst, len(end) - kept)
        print(f"1^{d} 0^{z}: at most {worst} cells of the ordered end lost")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
