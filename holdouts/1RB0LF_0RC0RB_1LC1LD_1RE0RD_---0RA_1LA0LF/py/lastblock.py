"""What the twin's extra 1 does at the right end of the tape.

The twin 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB runs this machine's table from a tape with one extra 1; at every
left-end record of the first 10^9 steps its tape is this machine's tape with the last block of 1s one cell longer.
This script runs this machine's table on the right end `0 1^n` (separator, then the last block, then blank) and on
`0 1^(n+1)`, with the head arriving at the separator from the left in each state that a right move can enter, until
the head leaves the region to the left.  It prints the exit state and the region for both.

For n >= 3 every arrival keeps the relation "the twin's last block is one longer" (or both halt): A and C make the
block longer, B and D make it `1 0 1^(n-2)` (two shorter), E halts at once.  For n <= 2, B and D leave the twin's
extra 1 detached from the last block (n = 2) or leave tapes of different shapes (n = 1), so the relation is not
local: in the run
from blank tape B reaches such a separator at steps 46,929 (n = 2) and 46,939 (n = 1), and at 2,160,641 and
2,160,651, and the runs rejoin only because of what lies left of the block.

usage: python3 py/lastblock.py [NMAX]
"""
import sys

TM = "1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF"
T = {}
for i, g in enumerate(TM.split("_")):
    for b in (0, 1):
        x = g[3 * b:3 * b + 3]
        T[("ABCDEF"[i], b)] = None if x[2] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, x[2])


def visit(s, w, lim=10 ** 5):
    tape = {i: int(c) for i, c in enumerate(w)}
    p = steps = 0
    while p >= 0:
        t = T[(s, tape.get(p, 0))]
        if t is None:
            return "halt", steps, ""
        tape[p], p, s = t[0], p + t[1], t[2]
        steps += 1
        if steps > lim:
            return "loop", steps, ""
    hi = max([i for i in tape if tape[i]] + [-1])
    return s, steps, "".join(str(tape.get(i, 0)) for i in range(hi + 1))


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    print("arrival  n   this machine (exit, steps, region)   twin (exit, steps, region)   relation kept")
    for s in "ABCDE":
        for n in range(1, nmax + 1):
            a = visit(s, "0" + "1" * n)
            b = visit(s, "0" + "1" * (n + 1))
            if a[0] == "halt" and b[0] == "halt":
                ok = "both halt"
            elif a[0] != b[0]:
                ok = "PART (different exit states)"
            else:
                ra, rb = a[2], b[2]
                ok = "yes" if rb == ra + "1" and ra.endswith("1") else "no: extra 1 detached" if rb == ra + "01" else "no: tapes part"
            print(f"{s}        {n:<3} {str(a):<36} {str(b):<28} {ok}")


if __name__ == "__main__":
    main()
