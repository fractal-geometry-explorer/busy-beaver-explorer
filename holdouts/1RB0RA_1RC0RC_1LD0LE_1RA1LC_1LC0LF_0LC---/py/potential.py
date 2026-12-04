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

How the path moves (checked by `laws`): in the new word, every old token j that is not absorbed starts at height
1 + h_j + 3 c_j, where c_j counts the "gains" before j (a K-like or Q-like token whose left neighbour answers B).
Token by token, with n the C-calls in:
    V, left A -> V;   V, left B -> K (n odd) or Q (n even), then V;   K-like, left A -> K (n even) or Q (n odd);
    K-like or Q-like, left B -> V (a gain: its left neighbour is absorbed into this V);   Q-like, left A -> absorbed.
This is the decoding of the final cells read in pairs: the cells of a round are pairs 00, 01, 10, and the hub's
three cells shift the reading by one, so a new V is a 01 pair followed by a 10 pair.

The parities come from the tree of the word (each K or Q closes the V it matches; checked by `structure`):
* D-units: y = x + 1 = 2^h + e, and e is a register: V: e -> 2e, K: e -> ceil(e/2), Q: e -> floor(e/2) + 1.  For a
  Dyck word w this gives e -> e + g(w) for every e, with g(empty) = 0, g(V w K w') = ceil(g(w)/2) + g(w') and
  g(V w Q w') = floor(g(w)/2) + 1 + g(w').  So a K or Q that closes V w becomes Q-like exactly when it is a Q and
  g(w) is odd, or a K and g(w) is even: the D-unit parity depends only on the subtree it closes.
* C-calls: f = 2^E - m n with E = h + 1 + 3c (the deficit of the potential) is a register too
  (V: 2f, or 2f + 2[f even] when the left answers B; K-like answering A: ceil(f/2); Q-like answering B: f/2;
  gains: 4f + 4 and 4f + 2), and across a subtree V w D it changes by f -> 2^(E_D - E_V) f + gamma, where gamma
  depends only on w, the two modes at D, and (for a bare V Q) the parity of f.

The inner weight Psi(u) = sum of 2^-h over the K and Q before the last V never grows, except by what the old final
descent sends into the new word.  This holds because a K-like token answering A moves up by at least one
(1 + h + 3c), and a Q absorbed by a V answering B is replaced by one new K or Q at a height of at least its own.
Every other K or Q becomes part of a V or disappears.  With Lambda <= 1 + 3 Psi + 2^-H (balanced word, final
descent of length H), the calls survive as long as 3 Psi + 2^-H < 1.  `psi` checks the monotonicity.

usage: python3 potential.py psi N        Psi on rounds 1..N-1, with the inflow bound from the old descent
       python3 potential.py structure N  check the two subtree laws on rounds 1..N-1
       python3 potential.py margin N     the survival sum, sum of 2^-(h+3c) over losing tokens, split into the
                                         inner word and the final descent, with the gains before the descent
       python3 potential.py laws N       check the token law and the height law on rounds 0..N-1
       python3 potential.py rounds N     check sigma_i >= 2 - Lambda_i on rounds 0..N-1 and Lambda < 2, h_L = 0,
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


def mids(u, xs):
    out = []
    for i, x in enumerate(xs):
        c = u[i] if i < len(u) else 'K'
        out.append('V' if c == 'V' else ('Q' if (c == 'K') == (x % 2 == 1) else 'K'))
    return out


def check_laws(u):
    xs, mode, ns, new = formulas(u)
    m = mids(u, xs)
    N = len(ns)
    out = ['V']
    start = []
    for i in range(N):
        left = mode[i + 1] if i + 1 < N else 'A'
        n = ns[i]
        start.append(len(out))
        if m[i] == 'V':
            out += ['V'] if left == 'A' else ['K' if n % 2 else 'Q', 'V']
        elif left == 'B':
            assert n >= 1
            out.append('V')
        elif m[i] == 'K':
            out.append('Q' if n % 2 else 'K')
    assert ''.join(out).rstrip('K') == new, "token law"
    H = [0]
    for c in new:
        H.append(H[-1] + (1 if c == 'V' else -1))
    h = c = 0
    for j in range(len(u)):
        left = mode[j + 1]
        if not (m[j] == 'Q' and left == 'A'):
            assert H[start[j]] == 1 + h + 3 * c, ("height law", j)
        if m[j] != 'V' and left == 'B':
            c += 1
        h += 1 if u[j] == 'V' else -1
    return new


def gval(w):
    """g of a Dyck word (see the docstring)."""
    def forest(i):
        g = 0
        while i < len(w) and w[i] == 'V':
            gi, i = forest(i + 1)
            g += (gi + 1) // 2 if w[i] == 'K' else gi // 2 + 1
            i += 1
        return g, i
    return forest(0)[0]


def check_structure(u, table):
    xs, mode, ns, new = formulas(u)
    m = mids(u, xs)
    h = c = 0
    f, E = [], []
    for i in range(len(u)):
        e = h + 1 + 3 * c
        f.append(2 ** e - (2 if mode[i] == 'B' else 1) * ns[i])
        E.append(e)
        if m[i] != 'V' and mode[i + 1] == 'B':
            c += 1
        h += 1 if u[i] == 'V' else -1
    st = []
    for i, t in enumerate(u):
        if t == 'V':
            st.append(i)
            continue
        j = st.pop()
        w = u[j + 1:i]
        g = gval(w)
        assert (xs[i] % 2 == 1) == (g % 2 == 0), ("D-unit parity", i)
        assert (m[i] == 'Q') == ((t == 'Q') == (g % 2 == 1))
        if len(w) <= 60:
            key = (w, t, mode[i], mode[i + 1], f[j] % 2 if w == '' else None)
            gamma = f[i] - 2 ** (E[i] - E[j]) * f[j]
            assert table.setdefault(key, gamma) == gamma, ("C-call register", i)
    return new


def main():
    cmd, k = sys.argv[1], int(sys.argv[2])
    if cmd == "psi":
        def psi(w):
            last = w.rfind('V')
            h = 0
            t = F(0)
            for i, ch in enumerate(w):
                if ch != 'V' and i < last:
                    t += F(1, 2 ** h)
                h += 1 if ch == 'V' else -1
            return t
        u = formulas("VKQ")[3]
        for r in range(1, k):
            xs, mode, ns, new = formulas(u)
            m = mids(u, xs)
            last = u.rfind('V')
            h = c = 0
            inflow = F(0)
            for j in range(len(u)):
                left = mode[j + 1]
                if j >= last and ((m[j] == 'K' and left == 'A') or (m[j] == 'V' and left == 'B')):
                    inflow += F(1, 2 ** (1 + h + 3 * c)) * (2 if m[j] == 'V' else 1)
                if m[j] != 'V' and left == 'B':
                    c += 1
                h += 1 if u[j] == 'V' else -1
            p0, p1 = psi(u), psi(new)
            assert p1 <= p0 + inflow, ("Psi grew", r)
            H = sum(1 if ch == 'V' else -1 for ch in u[:last]) + 1
            assert 3 * p0 + F(1, 2 ** H) < 1
            a = len(u) - len(u.lstrip('V'))
            print(r, "Psi * 2^a = %.6f" % float(p0 * 2 ** a), "inflow from the descent < 2^-%d" % (
                (inflow.denominator.bit_length() - inflow.numerator.bit_length()) if inflow else 10 ** 9), "H =", H,
                flush=True)
            u = new
    elif cmd == "structure":
        u = formulas("VKQ")[3]
        table = {}
        for r in range(1, k):
            u = check_structure(u, table)
        print("subtree laws hold on rounds 1 to", k - 1, "(", len(table), "subtrees of up to 60 tokens compared )")
    elif cmd == "margin":
        u = "VKQ"
        for r in range(k):
            xs, mode, ns, new = formulas(u)
            m = mids(u, xs)
            last = u.rfind('V')
            h = c = 0
            w_in = w_desc = F(0)
            cdesc = 0
            for j in range(len(u)):
                left = mode[j + 1]
                if j == last + 1:
                    cdesc = c
                if (m[j] == 'V' and left == 'B') or (m[j] == 'K' and left == 'A'):
                    w = F(1, 2 ** (h + 3 * c)) if h + 3 * c >= 0 else F(2 ** -(h + 3 * c))
                    if j > last:
                        w_desc += w
                    else:
                        w_in += w
                if m[j] != 'V' and left == 'B':
                    c += 1
                h += 1 if u[j] == 'V' else -1
            assert w_in + w_desc < 2
            a = len(u) - len(u.lstrip('V'))
            print(r, "inner * 2^a = %.4f" % float(w_in * 2 ** a), "descent: 2^%d" % (
                -(w_desc.denominator.bit_length() - w_desc.numerator.bit_length()) if w_desc else -10 ** 9),
                "gains before descent", cdesc, flush=True)
            u = new
    elif cmd == "laws":
        u = "VKQ"
        for r in range(k):
            u = check_laws(u)
        print("token law and height law hold on rounds 0 to", k - 1)
    elif cmd == "rounds":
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
