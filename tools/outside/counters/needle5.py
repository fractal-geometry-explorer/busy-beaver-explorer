"""Two binary counters, blocks of 5: the map in DeepMind's proof, as integers.

State (mode, V, L, Z): a left counter of L bits with value V (lowest bit next to the head) and a right number Z.
mode 1: the head is on Z's lowest bit.   mode 2: four blank cells lie between the head and Z.
It halts exactly when Z = 2^k in mode 2 with k = 3 mod 4.
"""
try:
    from gmpy2 import mpz, bit_scan1 as tz
except ImportError:
    mpz = int

    def tz(n):
        return (n & -n).bit_length() - 1


def step(s):
    """-> (next state or None if the machine halts, bits of a number of machine steps this surely takes)"""
    mode, V, L, Z = s
    if mode == 1:                                   # the left counter runs to its end while Z counts up with it
        n = (1 << (L - 1)) - (V >> 1)
        return (2, mpz(0), L + 1, (Z >> 1) + n), n.bit_length()
    k = tz(Z)
    m, s, W = k // 2, Z >> (k + 1), V + (1 << (k + 1)) - 1
    if k % 2 == 0:
        return (1, (2 * W + 1) << (5 * m + 1), L + 5 * m + 2, 2 * s + 1), k + 1
    if s:
        return (2, (2 * W + 1) << (5 * m + 4), L + 5 * m + 5, s), k + 1
    if m % 2:
        return None, k + 1
    a = 5 * m + 4                                   # Z was a power of two: the right side starts again from blank
    q = a // 2
    V2 = (1 << (5 * q)) - 1 + (((1 << (a + 1)) - 2) << (5 * q + 1))
    n = (1 << L) - 1 - W
    return (2, V2, L + a + 5 * q + 2, n), n.bit_length()


def bits(V, L):
    return [int(V >> i & 1) for i in range(L)]


def tape(s, state, mirror=False):
    mode, V, L, Z = s
    left = "0" + "".join("1%d" % b for b in bits(V, L)) + "11"
    right = ("0000" if mode == 2 else "") + "".join("%d0000" % b for b in bits(Z, int(Z).bit_length()))
    r = right[1:]
    return "%d %s|%s|%s" % ((state, r, right[0], left) if mirror else (state, left, right[0], r))
