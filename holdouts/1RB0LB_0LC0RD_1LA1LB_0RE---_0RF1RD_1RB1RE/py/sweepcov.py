"""Check that every sweep of the run is an instance of a theorem of lean/SweepAll.lean (observed coverage, not a proof).

usage: python3 holdouts/MACHINE/py/sweepcov.py [STEPS]     (from the repository root; default 1e8 steps)

A sweep starts when the head is in F on the blank cell right of the tape.  The tape left of the head is read as runs
(01)^n, n >= 1, separated by gaps; the active marker is the last gap that is not a single 0.  A sweep is covered when
  - the active gap is 10, 00, 000, 100 or 110 (Turn lemmas turn10 ... turn110), or there is none (turn_wall),
  - every gap right of it is a single 0, and
  - the tape ends `0 F>` (an even number of counters: sweep_even; odd: sweep_odd) or `0 0 F>` (after an odd sweep:
    sweep_after_odd, sweep_after_odd_even), with one counter covered by the rules single_*.
A tape with the pattern 1101 counts as uncovered (see the end of lean/SweepAll.lean).
Prints the kinds of sweeps with their counts, and the uncovered ones.
"""
import collections
import re
import sys

M = "1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE"
TURNS = {"10", "00", "000", "100", "110", None}


def table():
    t = [[None] * 2 for _ in range(6)]
    for s, row in enumerate(M.split("_")):
        for b in range(2):
            c = row[3 * b:3 * b + 3]
            t[s][b] = None if c == "---" else (int(c[0]), 1 if c[1] == "R" else -1, "ABCDEF".index(c[2]))
    return t


def classify(s):
    parts = re.split(r"((?:01)+)", "0" + s.lstrip("0"))
    gaps, runs = parts[0::2], parts[1::2]
    act = [i for i in range(1, len(runs)) if gaps[i] != "0"]
    j = act[-1] if act else 0
    gap = gaps[j] if act else (None if gaps[0] == "" else "left end " + gaps[0])
    k = len(runs) - j
    end = gaps[-1]
    ok = gap in TURNS and end in ("0", "00") and k >= 1
    return (gap or "wall", "odd" if k % 2 else "even", end), ok


def main(argv):
    steps = int(float(argv[0])) if argv else 10 ** 8
    t = table()
    tape = bytearray(1 << 22)
    pos = hi = 2000
    st = 0
    kinds, bad = collections.Counter(), []
    for n in range(steps):
        tr = t[st][tape[pos]]
        if tr is None:
            print("halts at step", n)
            return
        w, d, st = tr
        tape[pos] = w
        pos += d
        if pos > hi:
            hi = pos
        if st == 5 and pos == hi and tape[pos] == 0 and n > 50:
            text = bytes(tape[:pos]).decode("latin1").translate({0: "0", 1: "1"})
            key, ok = classify(text)
            if "1101" in text:
                key, ok = ("pattern 1101", "", ""), False
            kinds[key, ok] += 1
            if not ok and len(bad) < 10:
                bad.append((n + 1, key))
    for (key, ok), c in kinds.most_common():
        print(f"{c:>8}  {'covered  ' if ok else 'UNCOVERED'}  marker {key[0]}, {key[1]} number of counters, tape ends {key[2]} F>")
    print(f"{sum(kinds.values())} sweeps; uncovered: {sum(c for (k, ok), c in kinds.items() if not ok)}", bad)


if __name__ == "__main__":
    main(sys.argv[1:])
