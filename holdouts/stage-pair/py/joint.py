#!/usr/bin/env python3
"""The joint machine J of the stage pair, its closed tape language, and the Lean certificate.

J runs X = 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- and Y = 1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA on one tape.
Symbols: 0 and 1 (the machines agree), x (X has 1, Y has 0), y (X has 0, Y has 1).  A rule "ST left[head]right a b"
is a steps of X and b steps of Y from that word, after which both heads stand on the same cell again.  The first rule
that fits is used.

usage: joint.py close [KL KR]      size of the closed language, with KL cells left and KR cells right of the head
       joint.py lean               write ../lean/Cert.lean
       joint.py run N              N rules of J from blank tape, checked against direct runs of X and Y at the end
"""
import os
import sys
from collections import deque

MX = '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---'
MY = '1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA'
RULES = '''AA [0] 1 1
AE [0] 1 1
AE [1] 1 1
AE y[y] 1 3
AF 0[0] 1 3
BB [0] 1 1
BB [1] 1 1
BB [y]00 1 7
BB y01[y]x10y 17 1
BB x101[y]0 12 2
BB y01[y]0 8 2
BC [x] 1 1
BF [1] 1 1
CC [0] 1 1
CC [1] 1 1
CD 0[0] 1 3
CD 11[0] 1 5
CD [0]0y 5 1
CE [1] 1 1
DD [0] 1 1
DD [1] 1 1
DF y[0]010y 15 1
EA 0[0]0x 3 1
EA [0]0 1 3
EA 0[0] 3 1
EB [1] 1 1
EF 0[x] 1 3
EF [0] 1 1
EF [1] 1 1
FA 1[0] 3 1
FA 10[0]100 1 9'''


def table(m):
    t = {}
    for i, b in enumerate(m.split('_')):
        for r in (0, 1):
            x = b[3 * r:3 * r + 3]
            if x[0] != '-':
                t[i, r] = (int(x[0]), 1 if x[1] == 'R' else -1, 'ABCDEF'.index(x[2]))
    return t


TX, TY = table(MX), table(MY)
PX, PY = (0, 1, 1, 0), (0, 1, 0, 1)          # symbol -> X's cell, Y's cell
SYM = {(PX[s], PY[s]): s for s in range(4)}


def word_run(t, q, cells, p, n):
    """n steps on a finite word; the head may end one cell outside it"""
    c = list(cells)
    for _ in range(n):
        if not 0 <= p < len(c):
            return None
        w, d, q = t[q, c[p]]
        c[p] = w
        p += d
    return q, c, p


def rules():
    """rules as (state, left word nearest first, right word from the head, state', left', right', a, b): a rule that
    leaves its word on the left is written once for each symbol of the cell it moves to"""
    out = []
    for line in RULES.split('\n'):
        st, pat, a, b = line.split()
        a, b = int(a), int(b)
        qx, qy = 'ABCDEF'.index(st[0]), 'ABCDEF'.index(st[1])
        p = pat.index('[')
        w0 = ['01xy'.index(c) for c in pat if c in '01xy']
        for ext in [[]] + [[v] for v in range(4)]:
            w, q = ext + w0, p + len(ext)
            X = word_run(TX, qx, [PX[s] for s in w], q, a)
            Y = word_run(TY, qy, [PY[s] for s in w], q, b)
            if X is None or Y is None or X[2] < 0:
                continue
            assert X[2] == Y[2], line
            new = [SYM[u] for u in zip(X[1], Y[1])]
            e = X[2]
            out.append((6 * qx + qy, w[:q][::-1], w[q:], 6 * X[0] + Y[0], new[:e][::-1], new[e:], a, b))
            if not ext:
                break
    return out


def close(kl, kr, R):
    """least closed set: abstract configurations (state, kl cells, head + kr cells) and the (k+1)-grams of each side"""
    GL, GR = {(0,) * (kl + 1)}, {(0,) * (kr + 1)}
    S = {}
    halts, exits = set(), set()

    def ext(G, w, n, k):
        res = [w]
        for _ in range(n):
            res = [v + (s,) for v in res for s in range(4) if v[len(v) - k:] + (s,) in G]
        return res

    def find(c):
        st, L, Rt = c
        for r in R:
            if r[0] == st and L[:len(r[1])] == tuple(r[1]) and Rt[:len(r[2])] == tuple(r[2]):
                return r

    S[0, (0,) * kl, (0,) * (kr + 1)] = None
    while True:
        size = len(S), len(GL), len(GR)
        for c in list(S):
            st, L, Rt = c
            r = find(c)
            if r is None:
                if st == 30 and Rt[0] == 1:
                    halts.add(c)
                elif st == 30 and Rt[0] == 0 and L[:2] == (0, 0):
                    exits.add(c)
                else:
                    return None, c
                continue
            _, lp, rp, s2, ln, rn, _, _ = r
            for L1 in ext(GL, L, len(lp), kl):
                l2 = tuple(ln) + L1[len(lp):]
                for i in range(len(ln)):
                    GL.add(l2[i:i + kl + 1])
                for R1 in ext(GR, Rt[1:], len(rp), kr):
                    r2 = tuple(rn) + (Rt[:1] + R1)[len(rp):]
                    for i in range(1, len(rn)):
                        GR.add(r2[i:i + kr + 1])
                    S.setdefault((s2, l2[:kl], r2[:kr + 1]), c)
        if size == (len(S), len(GL), len(GR)):
            return (S, GL, GR, halts, exits), None


def code(w):
    n = 0
    for s in reversed(w):
        n = 4 * n + s
    return n


def lean(kl, kr):
    R = rules()
    (S, GL, GR, halts, exits), _ = close(kl, kr, R)
    keys = sorted(code(L + Rt) + 4 ** (kl + kr + 1) * st for st, L, Rt in S)

    def tree(a):
        if not a:
            return '.e'
        m = len(a) // 2
        if len(a) == 1:
            return '(f %d)' % a[0]
        return '(n %s %d %s)' % (tree(a[:m]), a[m], tree(a[m + 1:]))

    def wrap(s, w=116):
        out, line = [], ''
        for t in s.split(' '):
            if len(line) + len(t) + 1 > w:
                out.append(line)
                line = '  ' + t
            else:
                line = line + ' ' + t if line else t
        return '\n'.join(out + [line])
    o = ['import Joint', '', '/-! The rules of J and its closed language, generated by `py/joint.py lean`; do not edit '
         'by hand. -/', '', 'namespace StagePair', '',
         '/-- J\'s rules, first fit first. -/', 'def rules : List Rl := [']
    o.append(',\n'.join('  ⟨%d, %s, %s, %d, %s, %s, %d, %d⟩' % r for r in R) + ']')
    o += ['', '/-- The %d allowed words of %d cells left of the head, as a bit set. -/' % (len(GL), kl + 1),
          'def gramsL : Nat := 0x%x' % sum(1 << code(g) for g in GL), '',
          '/-- The %d allowed words of %d cells right of the head, as a bit set. -/' % (len(GR), kr + 1),
          'def gramsR : Nat := 0x%x' % sum(1 << code(g) for g in GR), '',
          'private abbrev n := Tr.n', 'private abbrev f (k : Nat) := Tr.n .e k .e', '',
          '/-- The %d abstract configurations, %d of them at the common halt and %d at the exit. -/'
          % (len(S), len(halts), len(exits)),
          wrap('def confs : Tr := ' + tree(keys)), '',
          'def cert : Cert := ⟨%d, %d, gramsL, gramsR, confs⟩' % (kl, kr), '', 'end StagePair', '']
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../lean/Cert.lean'), 'w').write('\n'.join(o))
    print('Cert.lean: %d rules, %d configurations' % (len(R), len(S)))


def run(n):
    R = {}
    for r in rules():
        R.setdefault(r[0], []).append(r)
    L, Rt, st, na, nb = [0] * 8, [0] * 8, 0, 0, 0     # both with the cell nearest the head last
    for i in range(n):
        for (_, lp, rp, s2, ln, rn, a, b) in R.get(st, ()):
            if L[-1:-len(lp) - 1:-1] == lp and Rt[-1:-len(rp) - 1:-1] == rp:
                break
        else:
            print('J stops after %d rules' % i, st, L[-9:], Rt[-9:])
            break
        if lp:
            del L[-len(lp):]
        del Rt[-len(rp):]
        L += ln[::-1]
        Rt += rn[::-1]
        L = [0] * (8 - len(L)) + L
        Rt = [0] * (8 - len(Rt)) + Rt
        st, na, nb = s2, na + a, nb + b
    for t, P, q, m in ((TX, PX, st // 6, na), (TY, PY, st % 6, nb)):
        tape, p, s = {}, 0, 0
        for _ in range(m):
            w, d, s = t[s, tape.get(p, 0)]
            tape[p] = w
            p += d
        want = {-1 - i: P[c] for i, c in enumerate(reversed(L)) if P[c]}
        want.update({i: P[c] for i, c in enumerate(reversed(Rt)) if P[c]})
        assert s == q and {k - p for k, v in tape.items() if v} == set(want)
    print('%d rules of J: %d steps of X and %d of Y, tapes and states as J says' % (n, na, nb))


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'close':
        kl, kr = map(int, sys.argv[2:4]) if len(sys.argv) > 3 else (4, 5)
        o, bad = close(kl, kr, rules())
        if o is None:
            print(kl, kr, 'no rule at', bad)
        else:
            print('%d+%d cells: %d configurations, %d left and %d right words, %d halting, %d at the exit'
                  % ((kl, kr) + tuple(map(len, o))))
    elif cmd == 'lean':
        lean(*map(int, sys.argv[2:4])) if len(sys.argv) > 3 else lean(4, 5)
    elif cmd == 'run':
        run(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
