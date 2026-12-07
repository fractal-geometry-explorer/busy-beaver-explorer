"""Sizes of the two drifts joined at each merge of an F05 run (item 47 of leads-50-20261207, 7 December 2026).

usage: python3 merge_sizes.py MACHINE STEPS        (this machine to 1e300: 20 s, 762 left-end events)

A merge makes a new drift that is the sum of the two drifts d_l = t_j - 5 t_(j-1) and d_r = t_(j+1) - 5 t_j around the
block j that ran out, up to a small offset (drift_origin.py, class 'sum').  A halt needs the sum within about 10 of
0, so a proof along that route would need a size ordering of the two (one always much smaller than the other).
For every such merge this prints the signs, log10 |d_r| / |d_l|, the same ratio for the newer drift over the older
one (each drift dated by the left-end event at which its value first appeared), and log10 |sum| / max(|d_l|, |d_r|),
how close the merge came to cancelling.
"""
import collections
import math
import sys

import fast


def lg(x):
    return math.log10(abs(x)) if x else -1.0


def merges(machine, N):
    h, r, s = fast.run(machine, N)
    top = h.top
    D = lambda l: [l[i + 1] - 5 * l[i] for i in range(len(l) - 1)]  # noqa: E731
    birth, rows, prev = {}, [], None
    for e in range(len(top)):
        db = D(top[e][2])
        if prev is not None:
            old = set(prev)
            for x in db:
                if x in old or any(abs(x - y) <= 16 for y in prev):
                    continue
                cand = [(abs(x - (prev[i] + prev[i + 1])), i) for i in range(len(prev) - 1)
                        if abs(x - (prev[i] + prev[i + 1])) <= 64]
                if cand:
                    i = min(cand)[1]
                    rows.append((e, prev[i], prev[i + 1], x))
        for x in db:
            birth.setdefault(x, e)
        prev = db
    return top, rows, birth


def main():
    sys.set_int_max_str_digits(0)
    m, N = sys.argv[1], float(sys.argv[2])
    top, rows, birth = merges(m, N)
    print(f"{m}: {len(top)} left-end events, {len(rows)} merges whose new drift is d_l + d_r (+ offset <= 64)")
    print("signs (d_l > 0, d_r > 0):", dict(collections.Counter((dl > 0, dr > 0) for _, dl, dr, _ in rows)))
    rat = [lg(dr) - lg(dl) for _, dl, dr, _ in rows]
    print(f"log10 |d_r|/|d_l|: from {min(rat):.2f} to {max(rat):.2f}, median {sorted(rat)[len(rat) // 2]:.2f}; "
          "half-decade histogram", sorted(collections.Counter(round(x * 2) / 2 for x in rat).items()))
    nw = [(lg(dr) - lg(dl)) * (1 if birth[dr] > birth[dl] else -1) for _, dl, dr, _ in rows if birth[dr] != birth[dl]]
    print(f"log10 |newer|/|older| ({len(nw)} merges with drifts of different ages): from {min(nw):.2f} to "
          f"{max(nw):.2f}; the newer is the smaller in {sum(x < 0 for x in nw)}")
    c = sorted(lg(x) - max(lg(dl), lg(dr)) for _, dl, dr, x in rows)
    print("log10 |d_l + d_r| / max(|d_l|, |d_r|), the five closest:", [round(v, 2) for v in c[:5]])


if __name__ == "__main__":
    main()
