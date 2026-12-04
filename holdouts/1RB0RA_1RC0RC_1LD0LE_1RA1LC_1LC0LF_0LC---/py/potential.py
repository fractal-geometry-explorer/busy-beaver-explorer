"""The potential that keeps the C-calls of the round map alive (README, "What keeps the calls alive").

Heights: h_0 = 0, a V raises the height by one, a K or Q lowers it by one.  Along a round, with n_i the C-calls into
token i and m_i = 2 if token i answers B, else 1, the potential is

    sigma_i = m_i * n_i / 2^h_i.

Token by token (left mode = the answer of token i+1):
    V, left A:          n -> 2n,             sigma unchanged
    V, left B:          n -> n or n - 1,     sigma loses at most 2^-h   (token i+1 is Q-like and answers B)
    K-like, left A:     n -> floor(n/2),     sigma loses at most 2^-h
    K-like, left B:     n -> 2n - 2,         sigma -> 8 sigma - 8 * 2^-h >= sigma - 2^-h when n >= 1
    Q-like, left A:     n -> n,              sigma unchanged (the token answers B, m = 2, and token i+1 answers A)
    Q-like, left B:     n -> 2n - 1,         sigma -> 8 sigma - 4 * 2^-h >= sigma when n >= 1
So sigma_i >= 2 - Lambda_i, where Lambda_i sums 2^-h_j over the tokens j < i that are a K or Q or a V followed by
a K or Q.  If Lambda(u) = Lambda_L < 2, every token of the word gets a C-call.  The D-units obey the same kind of
bound: (x_i + 1) / 2^h_i grows by at most 2^(1-h) at a K or Q, so x_L + 1 <= 1 + 2 Lambda < 5 when the word is
balanced (h_L = 0), and the tail (K^inf) gets at most 3 D-units; then the calls also reach every token the
decoding needs (the n-condition of roundmap.py).

usage: python3 potential.py rounds N     check sigma_i >= 2 - Lambda_i on rounds 0..N-1 and Lambda < 2, h_L = 0,
                                         x_L <= 3 on rounds 1..N-1; print Lambda - 1 and 2^-a (a = leading Vs)
       python3 potential.py random N     N random balanced words starting with V and Lambda < 2: the round is
                                         defined on each of them (roundmap.formulas raises otherwise)
"""
import random
import sys
from fractions import Fraction as F

from roundmap import formulas


def lam(u):
    """(Lambda(u), final height)."""
    h = 0
    s = F(0)
    for i, c in enumerate(u):
        nxt = u[i + 1] if i + 1 < len(u) else 'K'
        if c != 'V' or nxt != 'V':
            s += F(2) ** (-h)
        h += 1 if c == 'V' else -1
    return s, h


def check_round(u, strict=True):
    xs, mode, ns, new = formulas(u)
    L = len(u)
    h = 0
    acc = F(0)
    for i in range(L + 1):
        sigma = F(ns[i] * (2 if mode[i] == 'B' else 1)) / F(2) ** h
        assert sigma >= 2 - acc, ("potential", i)
        if i == L:
            break
        nxt = u[i + 1] if i + 1 < L else 'K'
        if u[i] != 'V' or nxt != 'V':
            acc += F(2) ** (-h)
        h += 1 if u[i] == 'V' else -1
    if strict:
        assert acc < 2 and h == 0 and xs[L] <= 3 and u[0] == 'V'
    return acc, new


def main():
    cmd, k = sys.argv[1], int(sys.argv[2])
    if cmd == "rounds":
        u = "VKQ"
        for r in range(k):
            acc, new = check_round(u, r > 0)     # round 0 (VKQ) is not balanced; rounds 1, 2, ... are
            a = len(u) - len(u.lstrip('V'))
            d = acc - 1
            print(r, len(u), "Lambda-1 = %.4e" % float(d) if d > 0 else "Lambda-1 = %s" % d,
                  "2^-a = %.4e" % 2.0 ** -a, "ratio %.4f" % float(d * 2 ** a), flush=True)
            u = new
    elif cmd == "random":
        random.seed(1)
        done = 0
        while done < k:
            n = random.randint(1, 20)
            body = ['V'] * n + ['D'] * n
            random.shuffle(body)
            u = 'V' + ''.join(c if c == 'V' else random.choice('KQ') for c in body) + random.choice('KQ')
            s, h = lam(u)
            if h != 0 or s >= 2:
                continue
            xs, mode, ns, new = formulas(u)
            assert new is not None and new[0] == 'V'
            done += 1
        print(k, "random words with Lambda < 2: the round is defined on all")


if __name__ == "__main__":
    main()
