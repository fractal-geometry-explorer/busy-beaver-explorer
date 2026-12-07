"""The Q-weight law of the round map, and the survival bound it gives (README, "The Q-weight of a round word").

Heights: h = 0 at the head, a V goes up one, a K or Q goes down one; a word is padded with Ks to end at height 0.
The weight of a K or Q is 2^-h, h its height before it.  W_Q(u) and W_K(u) are the total weights of the Qs and
of the Ks, P(u) the total weight of the Ks and Qs that come right after a V (the peaks).

Along a round, with n_i the C-calls into token i, m_i = 2 if token i answers B (else 1) and c_i the gains before
it (a K-like or Q-like token whose left neighbour answers B), the deficit is

    delta_i = 1 - m_i n_i / 2^(E_i),   E_i = 1 + h_i + 3 c_i.

E_i is also the height at which the image of token i starts in the next word (the height law of potential.py).
delta never decreases, and the round goes on (n >= 1) exactly while delta < 1.  It grows only at:
    a K-like token answering A with n odd: by 2^-E, and the token becomes a Q at height E of the next word;
    a V answering B with n even: by 2^-E, and the V emits a Q at height E;
    a gain: by 2^-E (K-like) or 2^-(E+1) (Q-like), and the token becomes a V at height E.
The C-calls that reach the blank tape are written there in binary, as Qs (1) and Ks (0).

The law (`law`, `random`):   W_Q(next(u)) = 1 - G(u),   G(u) = sum over the gains of the round (those on the
blank tape too) of the increment of delta at the gain.  So every round word after round 0 has W_Q <= 1.  (The Qs emitted by losses carry exactly the
deficit, and the Qs written on the blank tape carry the rest, 1 - delta_end, less what the gains took.)

The bound (`random`):   delta_end <= (W_Q(u) + W_K(u) + P(u)) / 2.
Token by token: every K or Q costs at most half its weight (E >= h + 1), except that a V answering B can cost the
full weight of the token after it, which is a peak.  With the law, a round word u has a next round as soon as
W_K(u) + P(u) < 1 (W_Q <= 1).  Lambda of the README is W_Q + W_K + 2P, so this is weaker than Lambda < 2.

usage: python3 qweight.py law N          rounds 0..N-1 of the run: the law, exactly; 1 - W_Q and W_K + P
       python3 qweight.py random N       N random words: the law, the bound, a(next) >= a (a = leading Vs)
       python3 qweight.py images L       every Dyck-prefix word of up to L tokens: the round words it maps to, and
                                         those of them that have no next round, by their leading Vs (all have W_Q <= 1,
                                         and W_K + P >= 1 where there is no next round)
       python3 qweight.py orbits N R     N random round words, R rounds each: how many die
"""
import itertools
import random
import sys
from collections import Counter
from fractions import Fraction as F

from closedset import nxt, random_dyck
from potential import mids
from roundmap import formulas


def pad(u):
    h = sum(1 if c == 'V' else -1 for c in u)
    return u + 'K' * max(h, 0)


def weights(u):
    """(W_Q, W_K, P) of the padded word."""
    u = pad(u)
    h = 0
    wq = wk = p = F(0)
    for i, c in enumerate(u):
        if c != 'V':
            w = F(1, 2 ** h)
            if c == 'Q':
                wq += w
            else:
                wk += w
            if i and u[i - 1] == 'V':
                p += w
        h += 1 if c == 'V' else -1
    return wq, wk, p


def lead(u):
    return len(u) - len(u.lstrip('V'))


def round_data(u):
    """(next word, G, delta at the end of the padded word).  Raises AssertionError if the round is not defined."""
    u = pad(u)
    xs, mode, ns, new = formulas(u)
    assert new is not None, "the new cells do not decode"
    m = mids(u, xs)
    N = len(ns)
    toks = list(u) + ['K'] * (N - len(u))
    h = c = 0
    G = F(0)
    for i in range(N):                     # the gains of the tail (the blank tape, below height 0) count too
        if i == len(u):
            dend = 1 - F((2 if mode[i] == 'B' else 1) * ns[i], 2 ** (1 + 3 * c))
        left = mode[i + 1] if i + 1 < N else 'A'
        E = 1 + h + 3 * c
        if m[i] != 'V' and left == 'B':
            G += F(2) ** -E if m[i] == 'K' else F(2) ** -(E + 1)
            c += 1
        h += 1 if toks[i] == 'V' else -1
    return new, G, dend


def is_dyck_prefix(u):
    h = 0
    for c in u:
        h += 1 if c == 'V' else -1
        if h < 0:
            return False
    return True


def main():
    cmd = sys.argv[1]
    if cmd == "law":
        u = "VKQ"
        for r in range(int(sys.argv[2])):
            new, G, d = round_data(u)
            wq = weights(new)[0]
            assert wq == 1 - G, ("law", r)
            _, wk, p = weights(u)
            print(r, "tokens", len(u), "a", lead(u), "W_K+P = %.4e" % float(wk + p),
                  "next: 1 - W_Q = G = %.4e" % float(G), flush=True)
            u = new
    elif cmd == "random":
        n = int(sys.argv[2])
        random.seed(1)
        done = undef = 0
        while done + undef < n:
            k = random.randint(1, 25)
            u = pad('V' * random.randint(1, 4) +
                    ''.join(c if c == 'V' else random.choice('KQ') for c in random_dyck(k)))
            wq, wk, p = weights(u)
            try:
                new, G, d = round_data(u)
            except AssertionError:
                undef += 1
                assert (wq + wk + p) / 2 >= 1, ("bound < 1 but no next round", u)
                continue
            done += 1
            assert weights(new)[0] == 1 - G, ("law", u)
            assert d <= (wq + wk + p) / 2, ("bound", u)
            assert lead(new) >= lead(u), ("leading Vs", u)
        print(n, "random words (", done, "with a next round): the law, the bound and a(next) >= a hold on all;",
              undef, "without a next round, all with (W_Q + W_K + P)/2 >= 1")
    elif cmd == "images":
        L = int(sys.argv[2])
        imgs = {}
        for k in range(1, L + 1):
            for t in itertools.product('VKQ', repeat=k):
                u = ''.join(t)
                if not is_dyck_prefix(u):
                    continue
                v = nxt(u)
                if v is not None:
                    imgs.setdefault(v, u)
        bad = [v for v in imgs if nxt(v) is None]
        for v in imgs:
            wq, wk, p = weights(v)
            assert wq <= 1, ("law", v)
            assert v not in bad or wk + p >= 1, ("bound", v)
        print(len(imgs), "round words are images of Dyck-prefix words of up to", L, "tokens;", len(bad),
              "of them have no next round. By leading Vs:", sorted(Counter(lead(v) for v in bad).items()))
        for v in sorted(bad, key=lambda v: (-lead(v), len(v)))[:8]:
            wq, wk, p = weights(v)
            print("  ", imgs[v], "->", v, "W_Q %.3f W_K+P %.3f" % (float(wq), float(wk + p)))
    elif cmd == "orbits":
        n, R = int(sys.argv[2]), int(sys.argv[3])
        random.seed(2)
        tot = dead = 0
        for _ in range(n):
            k = random.randint(1, 30)
            u = nxt('V' + ''.join(c if c == 'V' else random.choice('KQ') for c in random_dyck(k)) +
                    random.choice('KQ'))
            if u is None:
                continue
            tot += 1
            for r in range(R):
                v = nxt(u)
                if v is None:
                    dead += 1
                    print("dies after", r + 1, "rounds:", u[:100])
                    break
                u = v
                if len(u) > 4000:
                    break
        print(tot, "random round words,", R, "rounds each (or until 4000 tokens):", dead, "die")


if __name__ == "__main__":
    main()
