#!/usr/bin/env python3
"""The epoch's widget walk at token level, and the conversion automaton (8 December 2026).

Tokens: D = 1100 (doubler), o = 0110 (digit 0), i = 0010 (digit 1). An epoch takes the counter W to
    X = W + 2047 (pure visits; X starts with i),  Z = 011 . X[1:] (the widget left by the 110 visit),
    W' = 253952 visits of Z.
`Walk` is a copy of lean/Walk.lean (vis / wstep / uvis): the widget g sits between the new-grid part N and the
old-grid rest R. Checked against walk_B12 and against py/vx.py at cell level.

Facts (lean/Conv.lean proves the first one, for every counter):
  * pattern: the doubler pattern of W' is patE(X) followed by digits, where patE runs m := 0 over X:
    D: m -> 2m+1;  digit with bit b: doubler iff (b+m) even, m -> (b+m)//2;  then the digits incNil(m_end).
  * value: Val(W') = 253952 - C + Post - Loss + Emit, where C sums 2^(excess of N) over all widget steps of the
    epoch, Post sums it over the post-carries of U(o S) = D V(U S), Loss sums (2^L - 1) 2^e over the blank writes
    (L tokens at excess e) and Emit is the value of the digit left by U(blank) = D i or by a final 001. When W' has
    excess 17 and the old tape's image ends at excess e_inc this is 122880 - C + Post + 2^e_inc.
    Val(w) = sum over digits of bit * 2^(excess before the digit).
  * length: the walk ends (no widget left) after at most C' + Cap + 1 visits, C' the steps up to the last old token,
    Cap the sum of 2^excess over the new digits.

usage: conv.py check [N]     random counters: pattern and value formula
       conv.py bad           the InvC 2000 counter whose epochs 1-3 are impure (lean/Counterex.lean)
       conv.py real E1       the real run from epoch 12: flush visits, excess profile
       conv.py deep E1       the real run's final digit run: L' = 2(c_H + z_R) + 4, the limit word, the fraction
"""
import sys, random
from fractions import Fraction as Fr

PRE = list("oDDoDDDDDoDDooDDoDooDoDoDDDoDDoDoooDDDDo")
I1 = list("iooiiiiiiiiiioiii")
I0 = list("oooiiiiiiiiiioiii")
F12 = list("DoDDoDoDDDDDoDDoDoiiDoioiiiDDoiiiiiiii")
NVIS = 253952


def inc_nil(n):
    out = []
    while n > 0:
        n -= 1
        out.append('i' if n % 2 else 'o')
        n //= 2
    return out


def carry(L, j, m):
    """m visits at L[j] of the pure word L (in place); returns the visits passed past its end."""
    while m > 0 and j < len(L):
        t = L[j]
        if t == 'D':
            m *= 2
        elif t == 'o':
            if m % 2:
                L[j] = 'i'
            m //= 2
        else:
            if m % 2:
                L[j] = 'o'
            m = (m + 1) // 2
        j += 1
    return m


def pure_inc(L, m):
    c = carry(L, 0, m)
    if c:
        L.extend(inc_nil(c))


def excess(w):
    return sum(-1 if t == 'D' else 1 for t in w)


def val(w):
    e, v = 0, Fr(0)
    for t in w:
        if t == 'D':
            e -= 1
        else:
            if t == 'i':
                v += Fr(2) ** e
            e += 1
    return v


class Walk:
    """N . g . R . blank; g None once the widget is gone."""

    def __init__(self, R):
        self.N, self.g, self.R = [], '011', list(R)
        self.C = Fr(0)
        self.Post = Fr(0)
        self.e_inc = None
        self.j_inc = None
        self.Loss = Fr(0)
        self.Emit = Fr(0)

    def pure(self):
        # a widget with nothing behind it is already a pure tape: 011 = o, 001 = i, 000 = blank, 110 = D
        if self.g is None:
            return True
        if self.R:
            return False
        tail = {'011': ['o'], '001': ['i'], '000': [], '110': ['D']}.get(self.g)
        if tail is None:
            return False
        if self.g == '001':
            self.Emit += Fr(2) ** excess(self.N)
        self.N += tail
        self.g = None
        return True

    def visits(self, j, m):
        while m > 0:
            m = carry(self.N, j, m)
            if m == 0:
                return
            j = len(self.N)
            if self.g is None:
                if self.e_inc is None:
                    self.e_inc, self.j_inc = excess(self.N), len(self.N)
                new = inc_nil(m)
                self.Loss += (2 ** len(new) - 1) * Fr(2) ** excess(self.N)
                self.N.extend(new)
                return
            self.step()
            m -= 1

    def step(self):
        self.C += Fr(2) ** excess(self.N)
        g, R = self.g, self.R
        if g == '000':
            self.g = '011'
        elif g == '011':
            self.g = '001'
        elif g == '110':
            self.sweep()
        elif g == '001':
            if not R:
                self.N += ['o', 'o']
                self.g = None
            elif R[0] == 'D':
                del R[0]
                pure_inc(R, 1)
                self.N.append('o')
                self.g = '110'
            elif R[0] == 'o':
                del R[0]
                self.N.append('o')
                self.sweep()
            else:
                del R[0]
                self.N.append('o')
                self.g = '000'
        else:
            raise ValueError(g)

    def sweep(self):
        """U(D S) = D U(V S), U(o S) = D V(U S), U(i S) = D 011 S, U(blank) = D i."""
        R, post = self.R, []
        while True:
            if not R:
                self.N += ['D', 'i']
                self.Emit += Fr(2) ** excess(self.N[:-1])
                self.g = None
                break
            t = R.pop(0)
            self.N.append('D')
            if t == 'D':
                pure_inc(R, 1)
            elif t == 'o':
                post.append(len(self.N))
            else:
                self.g = '011'
                break
        for k in reversed(post):
            self.Post += Fr(2) ** excess(self.N[:k])
            self.visits(k, 1)


def epoch(w, one_by_one=True):
    """Returns (W', visits until the tape is pure, Walk)."""
    X = list(w)
    pure_inc(X, 2047)
    assert X[0] == 'i'
    T = Walk(X[1:])
    k = 0
    while one_by_one and not T.pure() and k < NVIS:
        T.visits(0, 1)
        k += 1
    if not T.pure():
        return None, None, T
    T.visits(0, NVIS - k)
    if T.e_inc is None:
        T.e_inc, T.j_inc = excess(T.N), len(T.N)
    return T.N, k, T


def pat_e(X):
    """The conversion automaton: True = doubler, over X and then over incNil(m_end)."""
    m, out = 0, []
    for t in X:
        if t == 'D':
            out.append(True)
            m = 2 * m + 1
        else:
            b = 1 if t == 'i' else 0
            out.append((b + m) % 2 == 0)
            m = (b + m) // 2
    return out + [t == 'o' for t in inc_nil(m)]


def check(n):
    random.seed(1)
    bad = 0
    for it in range(n):
        h, e = [], -8
        L = random.randint(5, 120)
        lo = random.choice([-3, -10, -40])
        while len(h) < L or e != 0:
            if e >= 1:
                t = 'D'
            elif len(h) >= L:
                t = 'D' if e > 0 else random.choice('oi')
            elif e <= lo:
                t = random.choice('oi')
            else:
                t = random.choice('Doi')
            h.append(t)
            e += -1 if t == 'D' else 1
        top = random.choice([I0, I1]) if it % 2 else [random.choice('oi') for _ in range(17)]
        w = PRE + h + top
        X = list(w)
        pure_inc(X, 2047)
        W2, k, T = epoch(w)
        if W2 is None:
            print('not pure after the epoch:', ''.join(w))
            continue
        p = pat_e(X)
        got = [t == 'D' for t in W2]
        ok_pat = got[:len(p)] == p and not any(got[len(p):])
        ok_val = val(W2) == NVIS - T.C + T.Post - T.Loss + T.Emit
        if not (ok_pat and ok_val):
            bad += 1
            print('MISMATCH', ok_pat, ok_val, ''.join(w))
    print(n, 'counters,', bad, 'mismatches')


def bad():
    w = PRE + ['o'] * 10 + list('ooooooooo' + 'iiiiii' + 'Do')
    print('counter', ''.join(w), 'excess', excess(w))
    W2, k, T = epoch(w)
    print('epoch 1: pure' if W2 else 'epoch 1: widget still there after %d visits (state %s, %d old tokens left)'
          % (NVIS, T.g, len(T.R)))
    print('the cell-level check of epochs 2-4 is in /mnt/project-files/.../window/conv/cell2.py (py/vx.py)')


def real(e1):
    w = PRE + F12 + I0
    for e in range(12, e1 + 1):
        X = list(w)
        pure_inc(X, 2047)
        p = pat_e(X)
        ex, mx = 0, -99
        for j, d in enumerate(p[:len(X)]):
            ex += -1 if d else 1
            if j >= 40:
                mx = max(mx, ex)
        W2, k, T = epoch(w)
        print('epoch %d: %d tokens, flush after %d visits, max new excess after Pre %d, value %.12f'
              % (e, len(w), k, mx, float(val(w))))
        w = W2


def deep(e1):
    """Per epoch: L = length of the final digit run of W, c_H = conversions (digit -> doubler) between Pre and
    that run, z_R = conversions inside it. The next run has length exactly 2(c_H + z_R) + 4."""
    w = PRE + F12 + I0
    tapes = []
    for e in range(12, e1 + 1):
        X = list(w)
        pure_inc(X, 2047)
        p = pat_e(X)
        k = len(X)
        while X[k - 1] != 'D':
            k -= 1
        cH = sum(1 for j in range(40, k) if X[j] != 'D' and p[j])
        zR = sum(1 for j in range(k, len(X)) if p[j])
        tapes.append(''.join(w))
        W2, _, _ = epoch(w)
        k2 = len(W2)
        while W2[k2 - 1] != 'D':
            k2 -= 1
        print('epoch %d: L %d, c_H %d (%.3f L), z_R %d (%.3f L), 2(c_H+z_R)+4 = %d, next L %d'
              % (e, len(X) - k, cH, cH / (len(X) - k), zR, zR / (len(X) - k), 2 * (cH + zR) + 4, len(W2) - k2))
        w = W2
    last = ''.join(w)
    for e, t in enumerate(tapes, 12):
        n = 0
        while n < len(t) and t[n] == last[n]:
            n += 1
        print('epoch %d: first %d of %d tokens already equal to epoch %d' % (e, n, len(t), e1 + 1))
    q = last[200:len(tapes[-1]) // 2]
    print('limit word from token 200 (%d tokens): D %d, o %d, i %d' % (len(q), q.count('D'), q.count('o'), q.count('i')))
    for n in (6, 10, 14):
        print('  distinct factors of length %d: %d' % (n, len(set(q[j:j + n] for j in range(len(q) - n)))))
    x = val(w) - int(val(w))
    bits = []
    for _ in range(2000):
        x *= 2
        bits.append(int(x >= 1))
        x -= bits[-1]
    print('fraction %.15f, binary 0.%s..., ones among 2000 bits: %d' % (float(val(w) - int(val(w))),
          ''.join(map(str, bits[:60])), sum(bits)))


if __name__ == '__main__':
    a = sys.argv[1:] or ['check']
    if a[0] == 'check':
        check(int(a[1]) if len(a) > 1 else 200)
    elif a[0] == 'bad':
        bad()
    elif a[0] == 'real':
        real(int(a[1]) if len(a) > 1 else 20)
    elif a[0] == 'deep':
        deep(int(a[1]) if len(a) > 1 else 33)
