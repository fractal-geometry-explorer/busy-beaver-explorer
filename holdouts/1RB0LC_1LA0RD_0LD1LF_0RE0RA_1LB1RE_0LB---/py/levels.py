"""The level map of 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- (observed, 7 December 2026), checked against the run.

usage: python3 holdouts/MACHINE/py/levels.py [STEPS] [--start B]      (from the repository root; default 3e9 steps)

The left part of the tape is a list of blocks (011)^n separated by the marker (01)^3 10110.  A *reset* is a moment
when the head, in state C, stands at the left end and the first block is whole (the tape starts 0 (01)^3 10110).
The script prints the list at every reset (`T r` after a count: a partly converted block, `m T r` = m converted,
r still to convert, written (101)^r 010110110) and the list the map below predicts from the previous reset.

The map, read off the run (heuristic):
  load     the first block n1 is turned into a budget x = 3 n1 + 7 (two left visits per unit: x += 3, n1 -= 1);
  convert  the blocks to its right are converted in order: a block y becomes 5y - 14 and costs 2y - 7
           (13 -> 51 -> 241 -> 1191 -> 5941, 44 -> 206); a block the budget cannot pay for stays split m T r
           (m converted, r left), and at the next pass m, r and the block after them are converted as one block
           of about m + r + n - 64 (646 T108 241 became 4642): this is how sizes off the 13 -> 51 -> ... ladder arise;
  append   if the conversion front reaches the right end with budget left, blocks 11 and 21 and then a new block 13
           for every 6 of budget are appended;
  then the next reset starts from the list without n1.
`--start B` runs the same table started in state B: that run is the mirror image of the run of
1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA--- (the same table up to renaming and mirroring), so the lists it prints are
that machine's lists read from its right end.
"""
import os
import re
import subprocess
import sys

M = "1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---"
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, "..", "..", "..")
ALPHA = 7
MERGE = 64     # measured: 646 T108 241 was converted as one block of 931 (cost 1860, result 4642)


def build():
    exe = "/tmp/rlesnap"
    src = os.path.join(REPO, "tools", "c", "rlesnap.c")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    return exe


def conv(tape):
    """The tape after the head's cell as a list: ints for whole blocks, ('P', m, r) for a split block, then stop."""
    s = tape.replace(" (01)^3 10110 ", " | ").replace("(011)^", "")
    s = re.sub(r" \(101\)\^(\d+) 010110110 ", r" T\1 ", s)
    toks = s.split()
    out, i = [], 0
    while i < len(toks):
        t = toks[i]
        if t == "|":
            i += 1
            continue
        if not t.isdigit():
            break
        if i + 1 < len(toks) and toks[i + 1].startswith("T") and toks[i + 1][1:].isdigit():
            out.append(("P", int(t), int(toks[i + 1][1:])))
            i += 2
            continue
        out.append(int(t))
        i += 1
    return out


def f(y):
    return 5 * y - 14


def g(y):
    return 2 * y - 7


def step(L):
    """The map from one reset to the next."""
    x = 3 * L[0] + ALPHA
    out, i = list(L[1:]), 0
    while i < len(out):
        e = out[i]
        if isinstance(e, int):
            if x >= g(e):
                x -= g(e)
                out[i] = f(e)
                i += 1
                continue
            u = max(0, (x - 6) // 2)
            out[i] = ("P", 21 + 5 * u, e - 8 - u)
            return out
        # a split block m T r has no marker before the next block n: the next pass converts m, r and n as one block
        _, m, r = e
        nxt = out[i + 1] if i + 1 < len(out) and isinstance(out[i + 1], int) else 0
        out[i:i + 2 if nxt else i + 1] = [m + r + nxt - MERGE]
    if x > 0:
        out += [11, 21] + [13] * max(0, (x - 26) // 6)
    return out


def fmt(L, width=110):
    s, i = [], 0
    while i < len(L):
        j = i
        while j + 1 < len(L) and L[j + 1] == L[i]:
            j += 1
        e = L[i]
        t = str(e) if isinstance(e, int) else "%dT%d" % (e[1], e[2])
        s.append(t + ("x%d" % (j - i + 1) if j > i else ""))
        i = j + 1
    r = " ".join(s)
    return r if len(r) <= width else r[:width] + " ..."


def main(argv):
    steps = float(argv[0]) if argv and not argv[0].startswith("-") else 3e9
    env = dict(os.environ, PREFIX="001010110110")
    if "--start" in argv:
        env["START_STATE"] = argv[argv.index("--start") + 1]
    p = subprocess.Popen([build(), M, str(steps), "L", "1", "0", "3,2"], stdout=subprocess.PIPE, text=True, env=env)
    prev = None
    agree = total = 0
    for line in p.stdout:
        if "|" not in line:
            print(line.strip())
            continue
        t, tape = line.split("|", 1)
        if not tape.startswith("C0"):
            continue
        L = conv(tape[2:])
        print(f"{int(t.split()[0]):>15,}  real   {fmt(L)}")
        if prev is not None and len(prev) > 1 and isinstance(prev[0], int):
            P = step(prev)
            k = min(len(P), len(L), 8)
            ok = all((a == b) if isinstance(a, int) and isinstance(b, int) else
                     (not isinstance(a, int) and not isinstance(b, int) and abs(a[1] - b[1]) <= 5 and abs(a[2] - b[2]) <= 2)
                     for a, b in zip(P[:k], L[:k]))
            agree += ok
            total += 1
            print(f"{'':>15}  model  {fmt(P)}   {'agrees on the first ' + str(k) if ok else 'differs'}")
        prev = L
    print(f"model agrees with the next reset on the first blocks in {agree} of {total} resets")


if __name__ == "__main__":
    main(sys.argv[1:])
