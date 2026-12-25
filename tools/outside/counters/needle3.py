"""Two binary counters, blocks of 3: the map in DeepMind's proof, as integers.

State (mode, V, L, Z): a left counter of L bits with value V (lowest bit next to the head) and a right number Z.
`mode` is the number of blank cells between the head and Z (0, 1 or 2).
It halts exactly when mode = 0 and Z = V.
"""
try:
    from gmpy2 import mpz, bit_scan1 as tz
except ImportError:
    mpz = int

    def tz(n):
        return (n & -n).bit_length() - 1


def place(mode, V, L, Z):
    return (mode if Z else 0, V, L, Z)              # blank cells before a blank right side are not there


def after_ones(K, W, L, s):
    p = K // 2
    if K % 2 == 0:
        return place(2, (1 << (3 * p)) - 1 + (W << (3 * p + 1)), L + 3 * p + 1, s)
    return place(1, (2 * W + 1) << (3 * p + 2), L + 3 * p + 3, s)


def one(V, L, Z):
    """the right side is a single 1 and then Z"""
    if Z & 1:
        return place(2, 2 * V, L + 1, Z >> 1)
    k = tz(Z)
    return after_ones(k, V + (1 << (k + 1)) - 2, L, Z >> (k + 1))


def step(s):
    """-> (next state or None if the machine halts, bits of a number of machine steps this surely takes)"""
    mode, V, L, Z = s
    if mode == 0:                                   # the left counter runs to its end while Z counts up with it
        n = (1 << L) - V
        return (None if Z == V else one(mpz(0), L, Z + n)), n.bit_length()
    k = tz(Z)
    m, s, W = k // 2, Z >> (k + 1), V + (1 << (k + 1)) - 1
    if mode == 1:
        return after_ones(k, W, L, s), k + 1
    if k % 2:
        return (0, (2 * W + 1) << (3 * m + 3), L + 3 * m + 4, s + 1), k + 1
    return one((2 * W + 1) << (3 * m + 1), L + 3 * m + 2, s + 1), k + 1


def bits(V, L):
    return [int(V >> i & 1) for i in range(L)]


def tape(s, state, mirror=False):
    mode, V, L, Z = s
    left = "0" + "".join("1%d" % b for b in bits(V, L)) + "11"
    right = "0" * mode + "".join("%d00" % b for b in bits(Z, int(Z).bit_length())) or "0"
    r = right[1:]
    return "%d %s|%s|%s" % ((state, r, right[0], left) if mirror else (state, left, right[0], r))
