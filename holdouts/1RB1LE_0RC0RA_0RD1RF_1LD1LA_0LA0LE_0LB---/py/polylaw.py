"""The counter law of c/omegafast.cpp, checked on random words (README, "Rounds as polynomial arithmetic").

s_a reads a word in the letters G, Z:  s_a(G t) = Z s_(a+1)(t),  s_a(Z t) = G s_0^a(t).
A row s_(a1), s_(a2), ... (s_(a1) reads first) is written as the polynomial P over F2 with one term per member: the last member stands at x^0 and
takes up a+1 places, then the one before it, and so on; n is the total of the a+1. One letter does this to (P, n):
    d = P(1);  the letter is swapped if d = 1;  e = 1 if Z is written, i = 1 if Z is read;  n' = n + e - i;
    P' = (x^e P + e + i x^n') / (1 + x).
Usage: python3 polylaw.py [words]
"""
import random
import sys


def direct(row, word):
    out = []
    for c in word:
        new = []
        for a in row:
            if c:                       # G
                new.append(a + 1)
                c = 0
            else:                       # Z
                new.extend([0] * a)
                c = 1
        row = new
        out.append(c)
    return row, out


def encode(row):
    p = n = 0
    for a in reversed(row):
        p |= 1 << n
        n += a + 1
    return p, n


def law(p, n, word):
    out = []
    for c in word:
        w = c ^ (bin(p).count("1") & 1)
        e, i = 1 - w, 1 - c
        n += e - i
        t = (p << e) ^ e ^ (i << n)
        q = carry = 0
        for k in range(t.bit_length()):  # exact division by 1 + x
            carry ^= t >> k & 1
            q |= carry << k
        assert carry == 0
        p = q
        out.append(w)
    return (p, n), out


def main():
    random.seed(1)
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    for _ in range(trials):
        row = [min(12, int(random.expovariate(0.7))) for _ in range(random.randint(1, 12))]
        word = [random.randint(0, 1) for _ in range(random.randint(1, 60))]
        end, a = direct(row, word)
        state, b = law(*encode(row), word)
        assert a == b and state == encode(end), (row, word)
    print(f"{trials} random rows and words: the letters written and the row left behind agree")


if __name__ == "__main__":
    main()
