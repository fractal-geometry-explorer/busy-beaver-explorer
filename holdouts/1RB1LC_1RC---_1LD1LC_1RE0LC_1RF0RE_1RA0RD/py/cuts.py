"""How the tape left of a cut repeats when every arrival at the cut is answered at once by the leftward ray.

usage: raysim 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD 1000000000 16384 | sed -n 2p | python3 py/cuts.py [MAXPERIOD]

Reads one snapshot of c/raysim.cpp ("step D lo cells"), shortens every alternating stretch longer than 300 cells (the
length mod 4 is all the ray sees) and cuts the tape 4 cells into each stretch longer than 1/50 of the sweep count.  Then it
runs the part left of the cut alone: a ray that arrives at the cut (E or F, going right) comes back as C with 0 0 in front
of the next tape.  Printed for each cut: the number of sweeps after which all walls are the same again (stretches longer
than 60 cells compared mod 4), the number of arrivals in that time, and the pairs `10` gained before the cut.  Computation
only; the second line printed is the Lean theorem `cycle16`.  Takes a second or two.
"""
import sys

M = "1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD"
T = {}
for _s, _r in enumerate(M.split("_")):
    for _b in (0, 1):
        _t = _r[3 * _b:3 * _b + 3]
        T[_s, _b] = None if _t[2] == "-" else (int(_t[0]), 1 if _t[1] == "R" else -1, ord(_t[2]) - 65)
C, E, F = 2, 4, 5


def stretches(s):
    out, i = [], 0
    for j in range(1, len(s) + 1):
        if j == len(s) or s[j] == s[j - 1]:
            out.append((i, j))
            i = j
    return out


def shape(s):
    return [min(b - a, 60 + (b - a) % 4) if b - a >= 60 else b - a for a, b in stretches(s)[:-1]]


def run(low, limit):
    """The tapes left of the cut at the starts of the sweeps until the shape is the first one again, and the arrivals."""
    t = [0] * (4 * limit) + list(map(int, low)) + [0] * 4
    x = lo = 4 * limit
    cut, s, k, arr, first, ln = x + len(low), C, 0, [], shape(low), len(low) - stretches(low)[-1][0]
    while k < limit:
        if x == cut:
            assert s in (E, F) and t[cut - 2:cut] == [0, 1]
            arr.append("ABCDEF"[s])
            t[cut - 1] = 0
            x, s = cut - 2, C
        w, d, s2 = T[s, t[x]]
        t[x] = w
        x += d
        s = s2
        if x < lo:
            lo = x
            if s == C:
                k += 1
                now = "".join(map(str, t[lo:cut]))
                if k % 8 == 0 and shape(now) == first:
                    a, b = stretches(now)[-1]
                    return k, "".join(arr), (b - a - ln) // 2
    return None


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 2048
    s = sys.stdin.readline().split()[3]
    sweeps = max(b - a for a, b in stretches(s))
    out, cuts = "", []
    for a, b in stretches(s):
        if b - a > sweeps / 50:
            cuts.append((len(out) + (s[a] == "0"), b - a))
        n = b - a if b - a <= 300 else 300 + (b - a) % 4
        out += s[a:a + n]
        if len(cuts) == 9:
            break
    for q, n in cuts[1:]:
        try:
            r = run(out[:q] + "1010", limit)
        except AssertionError:
            print(f"stretch of {n} cells: the ray arrives out of step with the pairs at this cut")
            continue
        print(f"stretch of {n} cells: " + (f"period {r[0]} sweeps, {len(r[1])} arrivals {r[1][:64]}, {r[2]} pairs gained" if r
                                           else f"no period up to {limit} sweeps"))


if __name__ == "__main__":
    main()
