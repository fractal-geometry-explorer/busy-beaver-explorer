"""Exact arithmetic for fixed-width Collatz slot machines (collatz_logspace.pdf, Appendix B and Section 5).

Everything here uses Python integers, so it is the reference that the fast scanner (scan.c) is checked against.

Conventions (as in the draft):
  T(x) = x/2 (x even), (3x+1)/2 (x odd).
  An *encoding* of width n is a list of records X_i = b_i + 3^{a_i} H, i = 0..n-1, sharing one 2-adic unknown H.
  Appendix B uses b_i = 1, a_i = i.
  A *block* (k, s, C) substitutes H = r + 2^k m with r = 3^{-s} C mod 2^k, 0 <= r < 2^k, and names the new unknown
  H' = beta + 3^s m with beta = (3^s r - C) / 2^k. It *realizes* the permutation g of the slots when
      T^k(b_i + 3^{a_i} r) = b_{g(i)} + 3^{a_{g(i)}} beta   and   u_k(b_i + 3^{a_i} r) = s + a_{g(i)} - a_i
  for every i. Then T^k(X_i(H)) = X_{g(i)}(H') for every H = r mod 2^k: the encoding comes back unchanged and the
  token in slot i has moved to slot g(i).
  Equivalently, with G_i the carry of the k-step trajectory of x_i = b_i + 3^{a_i} r (2^k T^k(x) = 3^u x + G):
      G_i = 2^k b_j - 3^u b_i - 3^{a_j} C,   j = g(i).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence


def T(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def run(x: int, k: int) -> tuple[int, int, int]:
    """Return (T^k(x), u, G) with u the number of odd inputs and 2^k T^k(x) = 3^u x + G."""
    u = 0
    G = 0
    y = x
    for t in range(k):
        if y & 1:
            G = 3 * G + (1 << t)
            u += 1
            y = (3 * y + 1) // 2
        else:
            y //= 2
    return y, u, G


@dataclass(frozen=True)
class Encoding:
    b: tuple[int, ...]  # offsets
    a: tuple[int, ...]  # exponents (distinct)

    @property
    def n(self) -> int:
        return len(self.b)

    @staticmethod
    def standard(n: int, c: int = 1) -> "Encoding":
        """Appendix B form with anchor c: X_i = c + 3^i H."""
        return Encoding(tuple([c] * n), tuple(range(n)))


def block_r_beta(k: int, s: int, C: int) -> tuple[int, int]:
    M = 1 << k
    r = (C * pow(pow(3, s, M), -1, M)) % M if k > 0 else 0
    num = pow(3, s) * r - C
    assert num % M == 0
    return r, num // M


def realized(enc: Encoding, k: int, s: int, C: int, to: Encoding | None = None) -> list[int] | None:
    """The permutation g realized by block (k, s, C) from enc to `to` (default enc), or None. Exact integers."""
    to = to or enc
    r, beta = block_r_beta(k, s, C)
    idx = {a: j for j, a in enumerate(to.a)}
    g = []
    for i in range(enc.n):
        y, u, _ = run(enc.b[i] + pow(3, enc.a[i]) * r, k)
        aj = enc.a[i] + u - s
        j = idx.get(aj)
        if j is None or y != to.b[j] + pow(3, aj) * beta:
            return None
        g.append(j)
    if len(set(g)) != enc.n:
        return None
    return g


def partial(enc: Encoding, k: int, s: int, C: int) -> list[int | None]:
    """Per slot: the destination if that slot alone satisfies the block condition, else None."""
    r, beta = block_r_beta(k, s, C)
    idx = {a: j for j, a in enumerate(enc.a)}
    out: list[int | None] = []
    for i in range(enc.n):
        y, u, _ = run(enc.b[i] + pow(3, enc.a[i]) * r, k)
        aj = enc.a[i] + u - s
        j = idx.get(aj)
        out.append(j if j is not None and y == enc.b[j] + pow(3, aj) * beta else None)
    return out


def compose(blocks: Sequence[tuple[int, int, int]]) -> tuple[int, int, int]:
    """Fold blocks in execution order into one (k, s, C): k and s add, C12 = 3^{s2} C1 + 2^{k1} C2."""
    k, s, C = 0, 0, 0
    for k2, s2, C2 in blocks:
        k, s, C = k + k2, s + s2, pow(3, s2) * C + (1 << k) * C2
    return k, s, C


def perm_mul(p: Sequence[int], q: Sequence[int]) -> list[int]:
    """Execution order: first p then q (i -> q[p[i]])."""
    return [q[p[i]] for i in range(len(p))]


def seed_for_program(enc: Encoding, blocks: Sequence[tuple[int, int, int]], start: int) -> tuple[int, int, int]:
    """A positive integer x = X_start(H0) whose first K steps run the blocks. Returns (x, K, S)."""
    K, S, C = compose(blocks)
    M = 1 << K
    H0 = (C * pow(pow(3, S, M), -1, M)) % M if K else 0
    x = enc.b[start] + pow(3, enc.a[start]) * H0
    # make it positive and keep the residue mod 2^K
    while x <= 0:
        x += M * pow(3, 0)
    return x, K, S


def run_program(enc: Encoding, blocks: Sequence[tuple[int, int, int]], start: int,
                end_enc: Encoding | None = None) -> int:
    """Run the packed seed for K steps and read the final slot from the odd count: u = S + a_end - a_start.
    end_enc: the slot form after the last block, when the forms change along the program."""
    end_enc = end_enc or enc
    x, K, S = seed_for_program(enc, blocks, start)
    _, u, _ = run(x, K)
    a_end = enc.a[start] + u - S
    return end_enc.a.index(a_end)


# ---------------------------------------------------------------- the two-record switch (Section 5, Step 2)

def switch_ok(x: int, k: int, s: int | None = None) -> bool:
    """Residue x mod 2^k is a seven-step-style switch: x and x+2 coalesce in k steps with equal odd counts,
    and x+1 stays distinct. (The draft's switch is x = 74, k = 7.)"""
    y0, u0, _ = run(x, k)
    y1, u1, _ = run(x + 1, k)
    y2, u2, _ = run(x + 2, k)
    return y0 == y2 and u0 == u2 and (y1, u1) != (y0, u0)


# ---------------------------------------------------------------- the six-step prefix (Section 6)

PREFIX = [(4, 1), (8, 2), (24, 4), (34, 5), (49, 7), (48, 8)]


def prefix_ok(q: int) -> bool:
    return all(run(64 * q + b, 6)[0] == 9 * q + c for b, c in PREFIX)


# ---------------------------------------------------------------- Appendix B data

APPENDIX_B = {
    "A": (54, 28, -104768838, [3, 0, 2, 6, 5, 7, 1, 4, 10, 8, 9, 11]),
    "B": (62, 33, 419848232958, [2, 3, 0, 1, 5, 6, 7, 9, 8, 11, 4, 10]),
}
