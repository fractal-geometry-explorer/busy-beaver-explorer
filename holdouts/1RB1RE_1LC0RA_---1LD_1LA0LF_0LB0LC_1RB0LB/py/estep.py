"""The step from an arrival in state E of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB to the next arrival (27 December 2026).

For each ending E a j (read from the run's arrivals, file in the format of c/arrivals.c), c/macro.c is run from
2 * 7 * 8 = 112 tapes: two contexts of 2 pieces, then a last piece (x, y) with x in 2..14 even and y in 0..9.
An ending is called uniform when all 112 runs reach the same new ending, leave the context alone, turn the last
piece into (x + 4, y + 1) and write the same pieces after it.  Prints one line per ending.

usage: gcc -O2 -o /tmp/macro c/macro.c && python3 py/estep.py /tmp/macro /tmp/arrivals.txt
"""
import collections
import subprocess
import sys

CTXS = [[(8, 3), (8, 3)], [(6, 5), (12, 2)]]
XS = [2, 4, 6, 8, 10, 12, 14]
YS = [0, 1, 2, 3, 4, 5, 7, 9]


def forms(macro, a, j):
    lines, keys = [], []
    for c in CTXS:
        for x in XS:
            for y in YS:
                ps = c + [(x, y)]
                lines.append(f"E {a} {j} {len(ps)} " + " ".join(f"{p} {q}" for p, q in ps))
                keys.append((tuple(c), x, y))
    out = subprocess.run([macro], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True).stdout.split("\n")
    f = collections.Counter()
    for (c, x, y), o in zip(keys, out):
        w = o.split()
        if w[0] != "NEXT":
            f[w[0] + (" (y = 0)" if y == 0 else "")] += 1
            continue
        n = int(w[4])
        P = [(int(w[5 + 2 * i]), int(w[6 + 2 * i])) for i in range(n)]
        if tuple(P[:len(c)]) != c:
            f["context changed"] += 1
            continue
        rest = P[len(c):]
        if not rest or rest[0] != (x + 4, y + 1):
            f["last piece not (x+4, y+1)"] += 1
            continue
        f[(w[1], int(w[2]), int(w[3]), tuple(rest[1:]))] += 1
    return f


def main():
    macro, arrivals = sys.argv[1], sys.argv[2]
    ends = sorted({(int(l.split()[1]), int(l.split()[2])) for l in open(arrivals) if l.startswith("E ")})
    nu = 0
    for a, j in ends:
        f = forms(macro, a, j)
        if len(f) == 1 and isinstance(next(iter(f)), tuple):
            (S, a2, j2, after), = f
            ps = " ".join(f"({p}, {q})" for p, q in after)
            print(f"E {a} {j}: uniform, last piece + (4, 1), then {ps or 'nothing'}, new ending {S} {a2} {j2}")
        else:
            nu += 1
            print(f"E {a} {j}: not uniform: " + ", ".join(f"{k} x{v}" for k, v in f.items()))
    print(f"{len(ends)} endings, {len(ends) - nu} uniform")


if __name__ == "__main__":
    main()
