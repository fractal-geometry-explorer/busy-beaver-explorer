"""For each modulus m, a round start K[a, c] with the remainders of the machine's own first one, K[74, 30], that halts.

With a = 2v and c = 2u (family 0) or 2u + 1 (family 1) a round is S (u, v) = (3u + K, v - u + D) or
B (u, v) = (3v + KB, u - v + DB) with a change of family.  A scheme is a list of moves B and blocks X_c = S^(A + c);
A depends on m only.  lean/AnyModulus.lean proves that this scheme works for every m; this script runs the orbits,
with the map as it is in lean/Map.lean.  About 20 s.
"""
from math import gcd

SCHEME = "X-2 B B B X-1 B X-2 B X-3 B X-4 B X-5 B X-1 B X2".split()
K, D, KB, DB, H = (-3, 4), (6, -1), (13, 0), (-5, 2), (5, -2)


def mapc(a, c):
    """One round; None if the machine halts in it."""
    assert a % 2 == 0 and a >= 4 and c >= 6
    if c % 2 == 0:
        return (a + 12 - c, 3 * c - 6) if c <= a + 8 else None if c <= a + 12 else (c - a - 10, 3 * a + 27)
    return (a - c - 1, 3 * c + 6) if c + 5 <= a else None if c < a else (c - a + 3, 3 * a)


def word(m):
    big, seen, x, i = 4 * m, {}, 1 % (4 * m), 0
    while x not in seen:
        seen[x] = i
        x = 3 * x % big
        i += 1
    period = i - seen[x]
    L = period * big // gcd(period, big)
    A = L * ((seen[x] + 8) // L + 1)
    return "".join(s if s == "B" else "S" * (A + int(s[1:])) for s in SCHEME)


def bezout(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b, x0, y0, x1, y1 = b, a - q * b, x1, y1, x0 - q * x1, y0 - q * y1
    return (a, x0, y0) if a > 0 else (-a, -x0, -y0)


def start(w, u0, v0, m):
    J, fam = 0, []
    for s in w:
        fam.append(J)
        J ^= s == "B"
    al, be, ga, p, q = 1, -1, -H[J], 1, 1                     # u - v - H[J] = al u + be v + ga; direction (p, q)
    for s, j in zip(reversed(w), reversed(fam)):
        if s == "S":
            al, be, ga = 3 * al - be, be, ga + al * K[j] + be * D[j]
            p, q = p, 3 * q + p
        else:
            al, be, ga = be, 3 * al - be, ga + al * KB[j] + be * DB[j]
            p, q = 3 * q + p, p
        g = gcd(p, q)
        p, q = p // g, q // g
    r = al * u0 + be * v0 + ga
    t = next(t for t in (0, 1) if (r - t) % m == 0)
    g, x, y = bezout(al, be)
    assert g == 1 and al * p + be * q == 0
    k = (t - r) // m
    n = max(0, -(u0 + m * x * k) // (m * p), -(v0 + m * y * k) // (m * q)) + 20
    return u0 + m * (x * k + n * p), v0 + m * (y * k + n * q)


if __name__ == "__main__":
    longest = 0
    for m in range(1, 31):
        w = word(m)
        u, v = start(w, 15, 37, m)
        a, c, n = 2 * v, 2 * u, 0
        assert (a - 74) % m == 0 and (c - 30) % m == 0
        state = (a, c)
        while state:
            state = mapc(*state)
            n += 1
        assert n == len(w) + 1
        longest = max(longest, n)
    print("moduli 1 to 30: a halting round start for each, longest orbit", longest, "rounds")
