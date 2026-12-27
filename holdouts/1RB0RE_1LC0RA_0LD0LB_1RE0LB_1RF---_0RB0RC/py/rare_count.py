"""How often the walk leaves the map, by counting: starts right after a push, `(X, y, 0, 3, Qn n)` with X = n, up to 400 rounds
(a round is a push, or a continue with the P event after it; `rd` in lean/Rare.lean).

    python3 rare_count.py [samples]     # one line per size: share that leaves, share * n^0.349, proved bound (40000/n)^(1/3)
"""
import random
import sys

from walk_lean import next_state


def leaves(rounds, n):
    s = (n, 8, 0, 3, ("Q", n % 2, n // 2 - 1))
    for _ in range(rounds):
        s = next_state(s)
        if s and s[4][0] == "P":
            s = next_state(s)
        if s is None:
            return 1
    return 0


if __name__ == "__main__":
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    random.seed(1)
    for e in range(1, 9):
        n0 = 10**e
        r = sum(leaves(400, random.randrange(n0, 2 * n0)) for _ in range(m)) / m
        print(f"n from 10^{e}: leaves {r:.5f}   * n^0.349 = {r * n0**0.349:.2f}   proved at most {min(1, (40000 / n0) ** (1 / 3)):.3f}")
