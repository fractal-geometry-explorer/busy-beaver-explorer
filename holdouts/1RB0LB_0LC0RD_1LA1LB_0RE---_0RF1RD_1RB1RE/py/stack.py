"""The marker stack of 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE (observed, 7 December 2026), checked against the run.

usage: python3 holdouts/MACHINE/py/stack.py [FROM] [TO]     (from the repository root; default 9.2e8 to 4e9 steps, ~1 min)

The tape is a list of numbers, n written (01)^n, separated by single 0s; some separators are markers 00 or 10.
Only the rightmost marker is active: write the tape right of it as  a M b1 0 b2 0 ... 0 bk  (k is even), the head
sweeping from the right end back to M and out again.  Per sweep (heuristic, read off the run):
  * M alternates 10 -> 00 -> 10; on 10 -> 00 the count a left of M loses 1, on 00 -> 10 b1 loses 1;
  * b_i gains (-1)^i for 2 <= i < k (even ones grow, odd ones shrink), and the last count b_k gains 2:
    separators after odd b's move one unit left per sweep, those after even b's stay put, the tape grows by one 01.
Events, when a count reaches 3:
  * E1: an odd b_j (3 <= j < k) reaches 3: it disappears, a new marker 10 stands between b_(j-1) and b_(j+1), a new
    last count 4 is appended, and the new marker is the active one (the old one freezes with its counts);
  * E2: a or b1 reaches 3: it disappears with the active marker, the next marker to the left becomes active again,
    and a new last count 4 is appended.
When no marker is left, the left end of the tape plays the marker's part (seen at 1.398e9 steps).
The script prints the real list after every event and checks, event by event, that the model reaches the same
list of markers (counts agree to within the few sweeps the events take, which the model does not follow).
"""
import os
import re
import subprocess
import sys

M = "1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE"
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, "..", "..", "..")
THR = 3


def build():
    exe = "/tmp/rlesnap"
    src = os.path.join(REPO, "tools", "c", "rlesnap.c")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    return exe


def parse(tape):
    """'0010 37 00 199 0 ... 0 4 0F0' -> counts, marker positions (between xs[p-1] and xs[p]) and their phases."""
    toks = tape.split()
    xs, seps = [], []
    for i, t in enumerate(toks):
        (xs if i % 2 else seps).append(t)
    xs = [int(x) for x in xs]
    marks = [i for i in range(1, len(xs)) if seps[i] in ("00", "10")]
    return xs, marks, {i: int(seps[i] == "10") for i in marks}


def run_to_event(xs, marks, phase):
    """Apply sweeps until the first event; return its name (lists are changed in place)."""
    while True:
        if not marks:
            return "no marker"
        p = marks[-1]
        k = len(xs) - p
        if phase[p]:
            xs[p - 1] -= 1
        else:
            xs[p] -= 1
        phase[p] ^= 1
        for i in range(2, k):
            xs[p + i - 1] += 1 if i % 2 == 0 else -1
        xs[-1] += 2
        if xs[p - 1] <= THR or xs[p] <= THR:
            del xs[p - 1 if xs[p - 1] <= THR else p]
            marks.pop()
            del phase[p]
            xs.append(4)
            return "E2"
        for i in range(3, k, 2):
            j = p + i - 1
            if xs[j] <= THR:
                del xs[j]
                marks.append(j)
                phase[j] = 1
                xs.append(4)
                return "E1"


def main(argv):
    lo = argv[0] if argv else "9.2e8"
    hi = argv[1] if len(argv) > 1 else "4e9"
    p = subprocess.Popen([build(), M, hi, "R", "1", lo, "2"], stdout=subprocess.PIPE, text=True)
    posts, prev_n = [], None
    for line in p.stdout:
        if "|" not in line:
            continue
        t, tape = line.split("|", 1)
        tape = " ".join(re.sub(r"\(01\)\^", "", tape).split())
        if not tape.endswith(" 0F0"):
            continue
        n = len(tape.split())
        if prev_n is not None and n != prev_n and tape.endswith(" 0 4 0F0"):
            posts.append((int(t.split()[0]), tape))
        prev_n = n
    same = differ = 0
    worst = 0
    for (t0, a), (t1, b) in zip(posts, posts[1:]):
        xs, marks, ph = parse(a)
        ys, mk1, _ = parse(b)
        ev = run_to_event(xs, marks, ph)
        if marks == mk1 and len(xs) == len(ys):
            same += 1
            worst = max(worst, max(abs(u - v) for u, v in zip(xs, ys)))
        else:
            differ += 1
            print(f"{t0:>15,} -> {t1:>15,}: model {ev} gives markers {marks[-3:]}, the run {mk1[-3:]}")
    print(f"{len(posts)} events after {lo} steps; the model reaches the same markers in {same} of {same + differ}"
          f" (counts within {worst})")


if __name__ == "__main__":
    main(sys.argv[1:])
