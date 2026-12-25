"""The exact number of machine steps in one pass, from the block list alone.

A round of the zigzag that grows a block of s ones costs 2s + 8 steps or so, and everything else in a pass is linear, so
the cost is quadratic in the blocks.  With R(r, A) = r^2 + 2rA + 7r:

  last block b even:   R(b/2 + 2, y_(k-1)) - 1
  b odd, stop at y_j:  R((y_j - 1)/2, y_(j-1)) - 1 + sum over the crossed blocks of g^2 + 7g + 6,
                       g = y_i/2 - 1 for j < i < k, and g = (b + 3)/2 for the last block

(an absent block is 0).  The coefficients were fitted on random lists and are integers with no residue; the test checks
the formula on fresh lists and on the run from blank tape.  Not proved.

usage: python3 py/stepcount.py N      steps at pass N (N to about 10^6; c/stepcount.c is faster)
"""
import sys

import passmap


def cost(y):
    """Steps of the pass from y to the next pass start; None if the pass halts or stops at a block of 1."""
    k, j = len(y), passmap.stop_index(y)

    def Y(i):
        return y[i - 1] if i >= 1 else 0

    def rounds(r, a):
        return r * r + 2 * r * a + 7 * r

    if j == k:
        return rounds(Y(k) // 2 + 2, Y(k - 1)) - 1
    if j == 0 or Y(j) == 1:
        return None
    gs = [Y(i) // 2 - 1 for i in range(j + 1, k)] + [(Y(k) + 3) // 2]
    return rounds((Y(j) - 1) // 2, Y(j - 1)) - 1 + sum(rounds(g, 0) + 6 for g in gs)


def steps_at(n):
    """Machine steps at pass start n, where pass start 0 is [2, 2] at step 17."""
    y, t = list(passmap.FIRST), 17
    for _ in range(n):
        t += cost(y)
        y = passmap.passmap(y)
    return t


if __name__ == "__main__":
    print(steps_at(int(sys.argv[1])))
