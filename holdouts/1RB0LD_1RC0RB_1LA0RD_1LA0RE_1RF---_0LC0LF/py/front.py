"""The front of the round tapes (lean/Lane.lean), checked on the run of py/defect.py.

usage: python3 py/front.py N     rounds 13 to N

A round tape is L^m x U. A lane is a word made of L and I L. Checked in every round:
  the lane at the front of U comes back one L longer in front, up to its last two words (Lane.lean, lane_step);
  m >= (k + 7) / 2 (Lane.lean, lead);
  among the first j words the number of L's never drops, for every j (Lane.lean, lc_mono).
Printed: how fast m grows, and how many words lie between the end of the lane and the last L.
"""
import sys
from defect import rounds


def lane(u):
    i = 0
    while i < len(u):
        if u[i] == "L":
            i += 1
        elif u[i:i + 2] == "IL":
            i += 2
        else:
            break
    return i


def main(n):
    prev = None
    steps, gaps, last_other = {}, [], None
    for k, s in rounds(n):
        m = s.index("x")
        w = s[:m] + s[m + 1:]                       # the same words without the defect
        assert 2 * m >= k + 6, k
        if prev is not None:
            pw, pm, pl = prev
            assert w.startswith("L" + pw[:pl - 2]), k
            a = b = 0
            for c, d in zip(pw, w):
                a, b = a + (c == "L"), b + (d == "L")
                assert b >= a, k
            steps[m - pm] = steps.get(m - pm, 0) + 1
            if m - pm != 1:
                last_other = k
        prev = w, m, lane(w)
        if k >= 100:
            gaps.append(w.rindex("L") + 1 - prev[2])
    print(f"rounds 13 to {n}: lane, front and doubler rules hold")
    print("growth of m per round: number of rounds", steps, "- last round with growth other than 1:", last_other)
    if gaps:
        gaps.sort()
        print(f"words from the end of the lane to the last L, rounds 100 to {n}: median {gaps[len(gaps) // 2]}, largest {gaps[-1]}")


if __name__ == "__main__":
    main(int(sys.argv[1]))
