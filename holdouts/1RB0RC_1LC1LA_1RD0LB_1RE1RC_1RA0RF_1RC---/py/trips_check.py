"""Compare c/trips.cpp with the machine itself: the configuration after n trip rules must be the tape after the number of
machine steps it reports.  usage: python3 holdouts/MACHINE/py/trips_check.py TRIPS_BINARY"""
import subprocess
import sys

TABLE = "1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---"
T = {(s, r): p[3 * r:3 * r + 3] for s, p in zip("ABCDEF", TABLE.split("_")) for r in range(2)}


def machine(state, steps):
    tape, h = {}, 0
    for _ in range(steps):
        w, d, s2 = T[(state, tape.get(h, 0))]
        tape[h] = int(w)
        h += 1 if d == "R" else -1
        state = s2
    ones = [i for i, v in tape.items() if v]
    return state, "".join(str(tape.get(i, 0)) for i in range(min(ones + [h]), max(ones + [h]) + 1)), h - min(ones + [h])


def game(start, n):
    out = subprocess.run([sys.argv[1], start, str(n), "1"], capture_output=True, text=True, check=True).stdout.split("\n")
    steps = int(out[0].split(" trip rules, ")[1].split()[0])
    f = out[1].split()
    i = f.index("G")
    m, o, L, G = f[0], int(f[1]), list(map(int, f[3:i])), list(map(int, f[i + 1:]))[::-1]
    left = "".join("1" * b + "0" for b in L)
    if m == "R":  # on the last cell but one of the block: b - 1 ones, then a gap 1 of the return phase
        left, right, state = left + "1" * (o - 1), "0" + "1" + "".join("0" * g + "1" for g in G), "B"
        head = len(left) - 1
        if not G:
            right = "01"
    else:
        left, right, state = left + "1" * o, "".join("0" * g + "1" for g in G), m
        head = len(left)
    s = left + right + "0"
    if head < 0:
        s, head = "0" + s, 0
    lo = min([i for i, c in enumerate(s) if c == "1"] + [head])
    hi = max([i for i, c in enumerate(s) if c == "1"] + [head])
    return steps, (state, s[lo:hi + 1], head - lo)


if __name__ == "__main__":
    k = 0
    for start in "ABCE":
        for n in list(range(0, 400)) + [1000, 5000, 20000]:
            steps, want = game(start, n)
            got = machine(start, steps)
            assert got == want, (start, n, steps, got, want)
            k += 1
    print(k, "configurations agree")
