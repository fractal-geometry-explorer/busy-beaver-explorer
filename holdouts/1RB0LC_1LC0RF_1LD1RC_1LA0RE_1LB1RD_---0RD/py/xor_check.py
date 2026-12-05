"""Check on the run from blank tape that one round trip of 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD is a running XOR
of a word of 4-cell letters (README.md, "The round trip is a running XOR").

usage (from the repository root):
  python3 holdouts/1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/py/xor_check.py [STEPS] [CUT]

At each left turn of the head (tools/cafit/snapturn.c, mode T: one snapshot per round trip, taken 40 cells after
the turn) the tape right of the left-end layer is blocks 1^m 0.  A block with m = 4k+3 is the letter word c^k s
(s = 1, c = 0, read left to right; s = 1110, c = 1111 as cells).  A block with m not 3 mod 4 is a defect: it is
left out, and the stretches between defects are checked separately.  For two consecutive round trips the check is

    z_before(i) = z_after(i + d) xor z_after(i + d - 1)

for every letter i of every stretch of at least 8 letters, with one shift d per stretch (the letters move along the
tape as it grows).  The last CUT blocks (default 3, the right-end layer) are left out.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..")
M = "1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD"


def word(s):
    out = []
    for b in re.findall(r"(1*)0", s):
        m = len(b)
        out += ([0] * (m // 4) + [1]) if m % 4 == 3 else [None]
    return out


def main():
    steps = int(float(sys.argv[1])) if len(sys.argv) > 1 else 30_000_000
    cut = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    snap = os.path.join(ROOT, "tools", "cafit", "snapturn")
    subprocess.run(["gcc", "-O2", "-o", snap, os.path.join(ROOT, "tools", "cafit", "snapturn.c")], check=True)
    proc = subprocess.Popen([snap, M, str(steps), "100000000", "T", "40"], stdout=subprocess.PIPE, text=True)
    prev = None
    trips = checked = bad = stretches = badstretches = defects = 0
    for ln in proc.stdout:
        p = ln.split()
        if not p or p[0] != "L":
            continue
        lo, turn, s = int(p[2]), int(p[7]), p[8]
        s = s[turn + 45 - lo:]           # right of the layer the new rightward sweep is rewriting
        s = s[s.find("0") + 1:]           # from a block boundary
        w = word(s)[:-cut]
        defects += sum(x is None for x in w)
        if prev is not None:
            trips += 1
            i = 1
            while i < len(prev):
                if prev[i] is None:
                    i += 1
                    continue
                j = i
                while j < len(prev) and prev[j] is not None:
                    j += 1
                if j - i >= 8:
                    best = None
                    for sh in range(-40, 41):
                        n = b = 0
                        for k in range(i, j):
                            q = k + sh
                            if not (1 <= q < len(w)) or w[q] is None or w[q - 1] is None:
                                continue
                            n += 1
                            b += prev[k] != (w[q] ^ w[q - 1])
                        if n >= (j - i) // 2 and (best is None or b < best[0]):
                            best = (b, n)
                    if best:
                        stretches += 1
                        checked += best[1]
                        bad += best[0]
                        badstretches += best[0] > 0
                i = j
        prev = w
    print(f"{M}: {steps} steps, {trips} round trips, {stretches} stretches between defects, {checked} letters "
          f"checked, {bad} mismatches in {badstretches} stretches; {defects} defect blocks in all snapshots")


if __name__ == "__main__":
    main()
