"""The level counts of 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA at its phase changes (observed, 7 December 2026).

usage: python3 holdouts/MACHINE/py/levels.py [STEPS]      (from the repository root; default 2e10 steps, ~2 minutes)

The tape is a list of blocks 1^k 00.  Almost all blocks have k = 6j + 1: a reservoir of k = 1 blocks at the left,
then level j = 1, 2, 3, ... (k = 7, 13, 19, 25, ...), each level a run of equal blocks headed by one block 6j - 1,
with a few odd blocks between levels.  The head reaches the right end of the tape only at a phase change; the
script prints, at each such moment, the count c_0 (reservoir) and c_j of every level, and checks the map read off
the run (heuristic):
    c'_(j+1) = c_j / 2  for j >= 1      (every level moves up one and halves),
    c'_1     = c_0 / 2                  (half the reservoir becomes level 1),
    c'_0     ~ 2.5 c_1                  (a new reservoir).
Two phase changes give c''_0 ~ 1.25 c_0 and c''_(j+2) ~ c_j / 4: the counts fall by about 5 per level.
"""
import collections
import os
import subprocess
import sys

M = "1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, "..", "..", "..")


def build():
    exe = "/tmp/runsnap"
    src = os.path.join(REPO, "tools", "c", "runsnap.c")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    return exe


def levels(runs):
    c = collections.Counter(a for a, b in runs if b == 2)
    return {(k - 1) // 6: c[k] for k in c if k % 6 == 1 and c[k] >= 2}


def main(argv):
    steps = argv[0] if argv else "2e10"
    p = subprocess.Popen([build(), M, steps, "R", "1", "0"], stdout=subprocess.PIPE, text=True)
    seen = []
    for line in p.stdout:
        if "|" not in line:
            print(line.strip())
            continue
        h, r = line.split("|", 1)
        runs = [tuple(map(int, x.split("."))) for x in r.split()]
        lv = levels(runs)
        if len(lv) < 4 or lv.get(0, 0) < 100:
            continue
        if seen and seen[-1][1].keys() == lv.keys() and all(abs(seen[-1][1][k] - lv[k]) <= 20 for k in lv):
            continue                      # the same phase change, a few records later
        seen.append((int(h.split()[0]), lv))
    print("phase changes (step: c_0 c_1 c_2 ...):")
    for t, lv in seen:
        print(f"{t:>16,}:  " + " ".join(str(lv.get(j, 0)) for j in range(max(lv) + 1)))
    print("\nmap check, real next counts against c'_(j+1) = c_j / 2 (levels 2..6):")
    worst = 0
    for (t0, a), (t1, b) in zip(seen, seen[1:]):
        if t1 - t0 < 0.05 * t0 or t0 < 2e6:     # the first changes are still settling
            continue
        d = [b.get(j + 1, 0) - a.get(j, 0) // 2 for j in range(1, 6)]
        worst = max(worst, max(abs(x) for x in d))
        print(f"{t1:>16,}:  c'_1 - c_0/2 = {b.get(1, 0) - a.get(0, 0) // 2:+d},  c'_(j+1) - c_j/2 = {d},"
              f"  c'_0 / c_1 = {b.get(0, 0) / max(1, a.get(1, 0)):.3f}")
    print(f"largest miss on levels 2..6: {worst}")


if __name__ == "__main__":
    main(sys.argv[1:])
