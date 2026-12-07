"""The run list of 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC, printed each time its shape changes (7 December 2026).

usage: python3 holdouts/MACHINE/py/runs.py [STEPS] [EVERY] [K]   (from the repository root; default 2e10 steps,
       a sample every 1000 right records, the last K = 12 items of the list)

Read as runs of 1s and 0s, the tape is a list of runs W^n (n words of four cells, 1011 or 0111: runs 3.1) and w^n
(n words of two cells, 10 or 01: runs 1.1), separated by three kinds of marker:
    a = (01)^6 0110 1111 0 ..   (runs [1.1]x6 2.1 4.1),   b = runs [1.1]x6 2.1 1.2,   c = runs [2.1]x2.
The script prints the list (W n, w n, a, b, c) each time the sequence of kinds changes.  What it shows (heuristic):
  * steady phase: the list ends W^X w^Y; every round trip of the head turns one W into three w at the far end of
    the W run and adds one cell at the right end (X falls by 1, Y grows by 3);
  * walk back: when X is used up, the head walks left turning each W run into a w run of 2n + 7 words (marker a
    becomes c) until it meets a run behind a marker b; it then turns back, halving every w run back into a W run,
    and the markers change, so that the marker sequence counts: the last marker goes c, b, a over three walks and
    the others behave like the digits of a counter;
  * the runs it leaves behind keep their lengths up to a few words: 988/991, 1981/1982, 3967/3970, 4144, ... and
    the last run grows by about 1.5 per walk until it is frozen as a new digit (61,627 at 9.3e10 steps).
"""
import os
import re
import subprocess
import sys

M = "1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC"
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, "..", "..", "..")


def build():
    exe = "/tmp/runsnap"
    src = os.path.join(REPO, "tools", "c", "runsnap.c")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    return exe


def tokrle(toks, maxp=4):
    out, i = [], 0
    while i < len(toks):
        best = (1, 1)
        for p in range(1, maxp + 1):
            k = 1
            while toks[i + k * p:i + (k + 1) * p] == toks[i:i + p] and i + (k + 1) * p <= len(toks):
                k += 1
            if k > 1 and k * p > best[0] * best[1]:
                best = (p, k)
        p, k = best
        if k > 1:
            out.append("[" + " ".join(toks[i:i + p]) + "]x%d" % k)
            i += p * k
        else:
            out.append(toks[i])
            i += 1
    return out


def compact(runs):
    s = " ".join(tokrle(runs))
    s = s.replace("[1.1]x6 2.1 4.1", "a").replace("[1.1]x6 2.1 1.2", "b").replace("[2.1]x2", "c")
    s = re.sub(r"\[3\.1\]x(\d+)", r"W\1", s)
    s = re.sub(r"\[1\.1\]x(\d+)", r"w\1", s)
    return s.split()


def main(argv):
    steps = argv[0] if argv else "2e10"
    every = argv[1] if len(argv) > 1 else "1000"
    k = int(argv[2]) if len(argv) > 2 else 12
    p = subprocess.Popen([build(), M, steps, "R", every, "0"], stdout=subprocess.PIPE, text=True)
    prev = None
    for line in p.stdout:
        if "|" not in line:
            print(line.strip())
            continue
        h, r = line.split("|", 1)
        c = compact(r.split())
        body = [x for x in c if re.fullmatch(r"[Ww]\d+|[abc]", x)]
        key = tuple(re.sub(r"\d+", "", x) for x in body)
        if key != prev:
            print(f"{int(h.split()[0]):>16,}  " + " ".join(body[-k:]))
        prev = key


if __name__ == "__main__":
    main(sys.argv[1:])
