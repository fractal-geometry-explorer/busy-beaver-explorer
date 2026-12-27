"""Checks the wall rule of lean/Walls.lean (`gap_law`, `gap_trip`) against direct runs of the machine.

random  : words A 0^g 111 with random A, random g and K: the rule's next word and gap against c/cyclemap.c (cell by cell).
run     : the machine's own run (c/cyc17.c): each cycle start is split as A 0^g1 111 0^g2 111 ... 0^gj 111 with all gaps at
          least 17 zeros, only A is run (symbolically), the gaps are computed, and the result is compared with the next start.

usage: python3 check_walls.py [CASES [LAST_CYCLE]]      (300 and 25 when omitted; about 20 s)
"""
import os
import random
import re
import subprocess
import sys
import tempfile

T = "1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---"
HERE = os.path.dirname(os.path.abspath(__file__))
ISLAND = {1: (2, 2), 3: (10, 7)}  # remainder r -> (zeros c used, pairs b made), island1 and island3 in Walls.lean


def wrun(word, zeros, n, limit=30000):
    """`wrun` of Walls.lean from `enter`: (left word, pairs, turns), or None if it halts or runs out."""
    l, f, q, t = [int(c) for c in word] + [0] * zeros + [1, 0, 1, 1, 1, 0], [1], 0, 0
    for _ in range(limit):
        if not f:
            if q == 3:
                return "".join(map(str, l)), n, t
            if q == 2:
                n, t, q = n + 1, t + 1, 0
                f.append(l.pop() if l else 0)
                continue
            if n == 0:
                return None
            n -= 1
            f += [0, 1]
        k = 6 * q + 3 * f.pop()
        if T[k] == "-":
            return None
        q = ord(T[k + 2]) - 65
        if T[k + 1] == "R":
            l.append(int(T[k]))
        else:
            f += [int(T[k]), l.pop() if l else 0]
    return None


def trip(a, gaps, r, n):
    """The trip of A 0^g1 111 ... 0^gj 111 with r zeros left and n pairs: (word, pairs, turns)."""
    if not gaps:
        return wrun(a, r, n)
    c, b = ISLAND[r]
    s, k = (gaps[-1] - c) % 4, (gaps[-1] - c) // 4
    inner = trip(a, gaps[:-1], s, b + 3 * k) if k >= 0 else None
    if inner is None:
        return None
    word, pairs, t = inner
    m = n - t - k
    if pairs < 1 or m < 0:
        return None
    return word + "0" * (2 * pairs - 2) + "1110", m, 0


def cycle(a, gaps, gap):
    r = gap % 4
    x = trip(a, gaps, r, gap - 2 - r)
    if x is None:
        return None
    word, pairs, t = x
    core = word.rstrip("0")
    return core, 2 * (pairs + t) + 2 + len(word) - len(core)


def build(name, folder):
    out = os.path.join(folder, name)
    subprocess.run(["gcc", "-O2", "-o", out, os.path.join(HERE, "..", "c", name + ".c")], check=True, stderr=subprocess.DEVNULL)
    return out


def main():
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    last = int(sys.argv[2]) if len(sys.argv) > 2 else 25
    rng = random.Random(7)
    with tempfile.TemporaryDirectory() as d:
        lines, want = [], []
        while len(want) < cases:
            a = "1" + "".join(rng.choice("01") for _ in range(rng.randint(3, 25)))
            gaps = [rng.randrange(35, 90) for _ in range(rng.randint(1, 3))]
            if any(g % 2 == 0 for g in gaps[1:]):
                continue  # the island rules need remainder 1 or 3, so only the first gap may be even
            gap = rng.randrange(301, 500, 2)
            x = cycle(a, gaps, gap)
            if x and x[0].endswith("0111"):
                lines.append(a + "".join("0" * g + "111" for g in gaps) + " %d" % gap)
                want.append(x)
        out = subprocess.run([build("cyclemap", d)], input="\n".join(lines), capture_output=True, text=True).stdout.splitlines()
        good = sum(o.split()[-1].lstrip("0") == w.lstrip("0") and int(o.split()[0]) == g for (w, g), o in zip(want, out))
        print("random words with 1 to 3 gaps: %d of %d agree with the cell-by-cell run" % (good, len(want)))
        ok = good == len(want)

        starts = []
        run = subprocess.run([build("cyc17", d), "200000000", str(last)], capture_output=True, text=True).stdout
        for line in run.splitlines():
            m = re.match(r"C (\d+) .* K (\d+) .* P (.*)", line)
            if m:
                w = "".join(x.split("^")[0] * int(x.split("^")[1]) if "^" in x else x for x in m[3].split())
                starts.append((int(m[1]), w + "111", int(m[2])))
        checked = 0
        for (i, w, g), (_, w2, g2) in zip(starts, starts[1:]):
            m = re.fullmatch(r"(.*?1)((?:0{17,}111)+)", w)
            if not m:
                continue
            gaps = [len(z) for z in re.findall(r"0+", m[2])]
            x = cycle(m[1], gaps, g)
            same = x is not None and x == (w2, g2)
            ok &= same
            checked += 1
            print("cycle %d: %d cells and gaps %s, K = %d: next start %s" % (i, len(m[1]), gaps, g, "as computed" if same else "DIFFERS"))
        print("%d cycles of the run checked" % checked)
    sys.exit(0 if ok and checked else 1)


if __name__ == "__main__":
    main()
