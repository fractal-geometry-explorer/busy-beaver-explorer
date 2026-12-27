#!/usr/bin/env python3
"""How many starts n of each level halt?  The map n -> 3n - 10 2^k + 3k + 14 (h_k < n < h_(k+1), halt at h_k) walked backwards.

  few.py        check injectivity up to 200,000, and count the halting starts per level for all thresholds h_1 .. h_3000 (a few s)
"""


def h(k):
    return 5 * 2 ** k - k - 6


def level(n):
    k = 0
    while h(k + 1) <= n:
        k += 1
    return k


def before(m):
    """The one number that the map sends to m, with its level, or None."""
    k = max(0, (m // 5).bit_length() - 3)
    for k in range(k, k + 5):
        q, r = divmod(m + 10 * 2 ** k - 3 * k - 14, 3)
        if r == 0 and max(0, h(k)) < q < h(k + 1):
            return q, k
    return None


def main():
    seen = {}
    for n in range(1, 200000):
        k = level(n)
        if n != h(k):
            m = 3 * n - 10 * 2 ** k + 3 * k + 14
            assert m > n and m not in seen
            seen[m] = n
            assert before(m) == (n, k)
    assert all((before(m) is None) == (m not in seen) for m in range(1, 200000))
    print("no two numbers up to 200,000 have the same next number")
    T = 3000
    count, longest = [0] * (T + 1), 0
    within = [[0] * (T + 1) for _ in range(4)]
    for t in range(1, T + 1):
        d, m = 0, h(t)
        while p := before(m):
            m, k = p
            d += 1
            count[k] += 1
            for D in (1, 2, 3):
                within[D][k] += d <= D
        longest = max(longest, d)
    for D in (1, 2, 3):
        assert max(within[D]) <= D * (D + 1)
    print("longest way back from a threshold:", longest, "rounds")
    for a, b in ((1, 10), (11, 100), (101, 1000), (1001, 2500)):
        c = count[a:b + 1]
        print(f"levels {a} to {b}: {sum(c) / len(c):.2f} halting starts per level, at most {max(c)}, none at {c.count(0)} of {len(c)} levels")


if __name__ == "__main__":
    main()
