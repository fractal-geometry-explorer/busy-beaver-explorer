"""The run of 1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB--- from blank tape in blocks of phases, exact.

usage: python3 blockiter.py [PHASES] [--ends]

While a counter runs (`... 1 0^a 1 0 1 (001)^b` or `... 1 0^a 1 000 1 (001)^b`, README.md) every phase is
Z -> 3(Z+1)/2 or, with a tick of the counter, 3(Z-1)/2 (Lean: phase_keep, phase_tick1, phase_tick3), so k phases
depend only on the low bits of Z and c/zblocks.cpp does them by halving, up to the end of the counter.  All other
phases are run by py/phaseiter.py, the machine itself on the run-length coded tape: the word after a phase depends
on the word and Z mod 4 only and Z' = (3Z + c)/2, so the phase is run twice with short runs of zeros of the right
residue mod 8 (and the two answers compared), and the long Z gets the same c.

It stops at the first counter that starts after PHASES phases.  `--ends` prints every phase between two blocks that
is not Z = 1 mod 4.  1,000,000 phases take less than a second (phaseiter.py: 4.1 hours).
"""
import argparse
import os
import subprocess
import tempfile
import time

from phaseiter import Halt, Lin, Rep, cells, gap_text, gaps, phase

HERE = os.path.dirname(os.path.abspath(__file__))


class Zeros:
    """The number Z, kept by c/zblocks.cpp."""

    def __init__(self, exe, z):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self("set", z)

    def __call__(self, *cmd):
        self.p.stdin.write(" ".join(map(str, cmd)) + "\n")
        self.p.stdin.flush()
        return self.p.stdout.readline().strip()


def build():
    if os.environ.get("ZBLOCKS"):          # an executable built by hand, e.g. with FLINT
        return os.environ["ZBLOCKS"]
    exe = os.path.join(tempfile.mkdtemp(), "zblocks")
    subprocess.run(["g++", "-O2", "-o", exe, os.path.join(HERE, "..", "c", "zblocks.cpp"), "-lgmpxx", "-lgmp"],
                   check=True)
    return exe


def word(g):
    """The tokens of the word with the gaps g (the inverse of phaseiter.gaps)."""
    out = [1]
    for pat, k in g:
        if k == 1:
            for x in pat:
                out += [0] * x + [1] if x < 4 else [Rep((0,), Lin(x)), 1]
        else:
            w = [c for x in pat for c in [0] * x + [1]]
            out += w * k if k < 4 else [Rep(tuple(w), Lin(k))]
    return out


def end_phase(g, r):
    """One phase of the word g with Z = r mod 8: the next word and c, Z' = (3Z + c)/2."""
    d = word(g)
    res = []
    for q in (3, 5):
        z = 8 * (q * cells(d) + 100) + r
        d2, z2, _ = phase(d, z)
        res.append((gaps(d2), 2 * z2 - 3 * z))
    assert res[0] == res[1], res
    return res[0]


def counter(g):
    """(index of the counter's gap, its value, 1 or 4 per tick, b) if the word ends in a counter, else None."""
    i = len(g)
    b = 0
    if i and g[-1][0] == (2,):
        b = g[-1][1]
        i -= 1
    if i >= 2 and g[i - 1] in (((1,), 1), ((3,), 1)) and len(g[i - 2][0]) == 1 and g[i - 2][1] == 1:
        return i - 2, g[i - 2][0][0], 1 if g[i - 1][0] == (1,) else 4, b
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("phases", type=float, nargs="?", default=1e6)
    ap.add_argument("--ends", action="store_true")
    a = ap.parse_args()
    z = Zeros(build(), 15)
    g = [((2,), 1), ((1,), 1)]
    n = 1
    t0 = time.time()
    while True:
        c = counter(g)
        ticks = 0
        if c:
            i, gap, per, b = c
            ticks = gap - 2 if per == 1 else (gap - 5) // 4
            if n >= a.phases and ticks >= 1000:
                break
        if ticks >= 8 and z("mod", 2) == "1":
            n += int(z("jump", ticks))
            b += ticks if per == 1 else 2 * ticks
            g = g[:i] + [((gap - per * ticks,), 1), g[i + 1], ((2,), b)]
            print(f"phase {n}: the counter is at {gap_text(g)} ({time.time() - t0:.0f} s)", flush=True)
            continue
        r = int(z("mod", 8))
        try:
            g2, c2 = end_phase(g, r)
        except Halt as e:
            print(f"HALT in phase {n}: {e}; word {gap_text(g)}, Z = {r} mod 8")
            return
        if a.ends and r % 4 != 1:
            print(f"  phase {n}, Z = {r} mod 8: {gap_text(g)}  ->  {gap_text(g2)}, Z' = (3Z {c2:+d})/2", flush=True)
        z("affine", c2)
        g = g2
        n += 1
    print(f"no halt before phase {n}; word {gap_text(g)}; Z has {z('bits')} bits, Z mod 10^30 = {z('low')}; "
          f"{time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
