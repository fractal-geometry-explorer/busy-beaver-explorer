#!/usr/bin/env python3
"""What a collapse does, digit by digit, and where a halt could come from (3 December 2026).

A collapse starts when the carry reaches digit k (a Z or an O) and the top T digit of the chain in front of it
(digit k-1) has too few blocks to give: 0 blocks (a borrow), or 1 block when digit k is an O.  The odd walls that
appear then sit at digit k, and every later carry that gets that far stops there, until the walls turn back into
Z, O and T digits.  Between two such carries the digits below k run through their counter and come back to all T;
the only things that carry over are the run of digit k-1 (only these carries take blocks from it) and digits
k, k+1, ...  So the collapse is a small system of its own:

    state:  t = run of digit k-1,  M = digits k, k+1, ...       one step: the sweep of the list
    E z | T[B1] T[b] T[t] | M      (B1, b: runs of the digits below, large)

Every step here is a sweep of the machine itself (py/cdigits.py, a symbolic run), and each is also looked up in
the Lean rule table (lean/Dsweep.lean, `Sw`).  `local` runs every start with t in {0, 1, 2}, digit k a Z or O with
run v0, then two more digits (Z, O, T or the end) with runs v1, v2, until the walls are Z, O and T again.  Result
(both machines alike):

* if v0, v1 and v2 are large (6 or more), every collapse ends back in Z, O and T digits, after 1 to 13 carries;
* every halt needs a small run next to the collapse: v0 <= 2, or v0 <= 5 with digit k+1 a T of run 0;
* for these large runs no step is missing from the Lean table.  The last ones missing (until 4 December 2026) were
  the wall b5_3 followed by a Z, a T or the end, where the carry goes on past b5_3 into a second chain of T digits;
  lean/Stops.lean now has them (`b53Gen`, `sweep_b5_3_*`).  The steps still missing are all in starts with 5 or
  fewer blocks next to the collapse (where halting is possible).

`check` runs the mirror machine directly (no model) from tapes built from the table, with runs of a few hundred in
place of the large ones: the halting starts must halt, the others must not halt within the step limit.

`forecast STATE_LINE_FILE` takes the last full state line (as lean.py writes them) and applies the exact cycle law
(digit 1 from the far end loses 2 blocks per cycle, digit j loses 3^j) to list the next digits to run out, and for
each the run of its far neighbour at that moment: the margin against the halting condition above.

    python3 py/cascade.py local b1|b2 > data/cascades_b1.txt
    python3 py/cascade.py check b1|b2
    python3 py/cascade.py forecast b1|b2 STATES.txt
    python3 py/cascade.py pairs b1|b2 STATES.txt     the margins as conserved pair quantities (see `pairs`)
"""
import collections
import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
MIRROR = {'b1': '1LB0RB_1LC0RA_1RB0LD_1LE1LD_1LB1LF_1RA---', 'b2': '1LB0RC_1RA0LD_1LA0RA_1LE1LD_1LA1LF_1RC---'}
QA = {'b1': 'A', 'b2': 'C'}
BIG = 10 ** 6
NORMAL = {'Z', 'O', 'T'}
RUNS0 = [0, 1, 2, 3, 4, 5, 6, 5 * BIG]
RUNS1 = [0, 1, 2, 5 * BIG]
RUNS2 = [0, 1, 5 * BIG]


def sh(M):
    return ' '.join('[%s]%s' % (r if r < BIG // 2 else 'big', w) for w, r in M)


class Local:
    def __init__(self, which):
        import caccel as C
        import dsweep_check as K
        self.C, self.K = C, K
        C.use(which)
        self.R = K.rules(which)

    def arrive(self, t, b, M, B1=7 * BIG, z=5):
        """one carry that reaches digit k: (new digit k-1, new M, in the Lean table?)"""
        C, K = self.C, self.K
        st = (False, list(reversed(M)) + [('T', t), ('T', b), ('T', B1)], z, 'E')
        C.register(st)
        intab = bool(K.step(self.R, K.canon(K.to_digits(st))))
        r = C.SPEC.sweep(st, carry=C.CARRY)
        if r[0] != 'ok':
            return ('FAIL', r[0]), None, intab
        hf = list(reversed(r[1][1]))
        assert hf[0] == ('Z', B1), sh(hf)
        if hf[1] == ('Z', b) and len(hf) > 2 and hf[2][0] == 'Z' and abs(hf[2][1] - t) <= 3:
            return hf[2], hf[3:], intab
        return hf[1], hf[2:], intab           # digit k-1 is gone: digit k-2 is the new top

    def cascade(self, t, M, maxarr=40):
        b, tr, miss = 2 * BIG, [], []
        for i in range(maxarr):
            if i > 0 and all(w in NORMAL for w, _ in M):
                return tr, miss, 'ok'
            if M[0][0] == 'T':
                return tr, miss, 'passes'          # digit k is a T again: the next carries go past it
            top, M2, intab = self.arrive(t, b, M)
            tr.append(sh(M[:3]))
            if not intab:
                miss.append(sh(M[:3]))
            if M2 is None:
                return tr, miss, top[1]            # 'halt'
            if top[0] != 'Z':
                return tr, miss, 'top-' + top[0]
            if top[1] > BIG // 2 and t < BIG // 2:
                b = (3 + i) * BIG
            t, M = top[1], M2
        return tr, miss, 'long'


def starts():
    for t, w0, v0 in itertools.product([0, 1, 2], ['Z', 'O'], RUNS0):
        for w1 in ['Z', 'O', 'T', 'END']:
            for v1 in (RUNS1 if w1 != 'END' else [0]):
                for w2 in (['Z', 'O', 'T', 'END'] if w1 != 'END' else ['END']):
                    for v2 in (RUNS2 if w2 != 'END' else [0]):
                        yield (t, w0, v0, w1, v1, w2, v2)


def digits_of(key, big):
    t, w0, v0, w1, v1, w2, v2 = key
    s = lambda v: big if v >= BIG else v
    M = [(w0, s(v0))]
    if w1 != 'END':
        M.append((w1, s(v1)))
        if w2 != 'END':
            M += [(w2, s(v2)), ('T', 11 * big // 5), ('Z', 13 * big // 5)]
    return t, M


def local(which):
    L = Local(which)
    res, miss = {}, collections.defaultdict(list)
    for key in starts():
        t, M = digits_of(key, 5 * BIG)
        tr, ms, out = L.cascade(t, M)
        res[key] = (out, len(tr))
        for m in ms:
            miss[m].append(key)
    print('# %s: %d collapse starts: %s' % (which, len(res), dict(collections.Counter(v[0] for v in res.values()))))
    big = [k for k in res if k[2] >= 6 and k[4] not in (0, 1, 2) or (k[2] >= 6 and k[3] == 'END')]
    big = [k for k in big if k[6] not in (0, 1) or k[5] == 'END']
    print('# runs v0 >= 6, v1, v2 large: %s' % dict(collections.Counter(res[k][0] for k in big)))
    print('# halting starts by (t, digit k, v0): count, then the digits after it')
    by = collections.defaultdict(list)
    for k, v in res.items():
        if v[0] == 'halt':
            by[k[:3]].append(k[3:])
    for k in sorted(by):
        print('#   t=%d %s v0=%d: %d of %d' % (k + (len(by[k]), sum(1 for x in res if x[:3] == k))))
    lo = [k for k in by if k[2] >= 3]
    print('#   with v0 >= 3 only when digit k+1 is a T of run 0:', all(x[0] == 'T' and x[1] == 0 for k in lo for x in by[k]))
    print('# steps missing from the Lean table, starts with v0 >= 6 and v1, v2 large (first digits of M shown):')
    bigs = set(big)
    shapes = collections.Counter()
    for m, ks in miss.items():
        n = sum(1 for k in ks if k in bigs)
        if n:
            shapes[' '.join(w.split(']')[1] for w in m.split()[:2])] += n
    for s, n in sorted(shapes.items()):
        print('#   %s  (%d times)' % (s, n))
    if not shapes:
        print('#   none')
    for k in sorted(res):
        print('%d %s %s %s %s %s %s' % k, res[k][0], res[k][1])
    return res


def wbits(w):
    if w in ('Z', 'O', 'T'):
        return {'Z': '100000', 'O': '1010', 'T': '111000'}[w]
    a, b = w[1:].split('_')
    return '1' * int(a) + '0' * int(b)


def direct(which, far, z, N):
    """the mirror machine from 0^inf [far ... near] (1000)^z 1 0 A> 0^inf: ('HALT', steps) or ('running', N)"""
    s = ''.join('1000' * r + wbits(w) for w, r in far) + '1000' * z + '10'
    T = {}
    for i, x in enumerate(MIRROR[which].split('_')):
        for c in (0, 1):
            y = x[3 * c:3 * c + 3]
            T[('ABCDEF'[i], c)] = None if y[2] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
    off = 1 << 20
    tape = bytearray(2 * off + len(s) + (1 << 20))
    for i, ch in enumerate(s):
        tape[off + i] = ch == '1'
    h, q, n = off + len(s), QA[which], 0
    while n < N:
        tr = T[(q, tape[h])]
        if tr is None:
            return 'HALT', n
        tape[h], d, q = tr
        h += d
        n += 1
    return 'running', n


def check(which, nh=30, nok=4, big=400, N=5 * 10 ** 7):
    L = Local(which)
    random.seed(7)
    keys = list(starts())
    halt, ok = [], []
    for key in random.sample(keys, 400):
        t, M = digits_of(key, 5 * BIG)
        (halt if L.cascade(t, M)[2] == 'halt' else ok).append(key)
    bad = 0
    for key in halt[:nh] + ok[:nok]:
        t, M = digits_of(key, big)
        far = list(reversed([('T', 3 * big // 4), ('T', big // 2), ('T', t)] + M))
        r = direct(which, far, 5, N)
        want = key in halt
        good = (r[0] == 'HALT') == want
        bad += not good
        print(which, key, 'halts' if want else 'absorbed', '->', r, '' if good else 'MISMATCH')
    print(which, 'mismatches:', bad)
    return bad


def forecast(which, path, events=8):
    import caccel as C
    import lean as LN
    from fractions import Fraction as F
    C.use(which)
    st, T, _ = LN.parse_shown(open(path).read().strip().splitlines()[-1])
    d = st[1]
    i0 = next(i for i, (w, r) in enumerate(d) if w in NORMAL)
    a = [F(r) for _, r in d[i0:i0 + 80]]
    print('%s at %.4e steps: far end %s, digits from the far end %s ...' % (which, T, d[:i0], [int(x) for x in a[:5]]))
    drain = lambda j: 2 if j == 0 else 3 ** (j + 1)
    cyc = F(0)
    for ev in range(events):
        life = [a[j] / drain(j) for j in range(len(a))]
        j = min(range(len(a)), key=lambda i: life[i])
        c = life[j]
        a = [a[i] - drain(i) * c for i in range(len(a))]
        cyc += c
        nb = 'the far end' if j == 0 else 'run %.0f' % float(a[j - 1])
        print('  digit %d runs out after %.1f more cycles (%.0f in all); far neighbour: %s' % (j + 1, c, cyc, nb))
        a = a[:j] + a[j + 1:]


def pairs(which, path):
    """The margins as conserved pair quantities (4 December 2026).  Under the cycle law digit j (from the far end,
    j >= 1) loses 3^(j+1) blocks per cycle and the oldest (j = 0) loses 2.  Then for each pair of neighbours
    D_j = a_(j-1) - a_j / 3 (j >= 2) does not change while both drain, nor when an older digit runs out (both move
    one place down, both drains divide by 3).  Digit j runs out before digit j-1 exactly when D_j > 0, and at that
    moment its far neighbour has D_j blocks: the margin of the collapse IS D_j.  When it runs out the pairs on both
    sides join: D' = D_j + D_(j+1) (plus the few blocks the collapse itself adds).  For the oldest pair the quantity
    is E = a_0 - 2 a_1 / 9.  This prints the D_j of the last state line, which follow the law
    D = -(3^m + 18) (m one more for each later-born digit) wherever no collapse has touched them, and the positive
    ones (the next middle collapses and their margins)."""
    import caccel as C
    import lean as LN
    from fractions import Fraction as F
    C.use(which)
    st, T, _ = LN.parse_shown(open(path).read().strip().splitlines()[-1])
    d = st[1]
    i0 = next(i for i, (w, r) in enumerate(d) if w in NORMAL)
    a = [r for _, r in d[i0:]]
    tt = [w == 'T' for w, _ in d[i0:]]
    print('%s at %.4e steps: far end %s; E = a0 - 2 a1 / 9 = %s' % (which, T, d[:i0], F(9 * a[0] - 2 * a[1], 9)))
    law, pos, other = [], [], []
    for j in range(2, len(a)):
        if not (tt[j - 1] and tt[j]):
            continue
        D = F(3 * a[j - 1] - a[j], 3)
        m = power3(-(D + 18))
        if m is not None:
            law.append((j, m))
        elif D > 0:
            pos.append((j, D))
        else:
            other.append(j)
    print('pairs of T digits with D_j = -(3^m + 18) exactly: %d (j = %s)' % (len(law), compact([j for j, _ in law])))
    print('  m - j along them: %s' % compact(sorted({m - j for j, m in law})))
    print('other negative D_j (touched by earlier collapses or caught mid-cycle): %d' % len(other))
    for j, D in pos:
        print('D_%d = +%.4e: digit %d will run out before its far neighbour, margin %.4e blocks' % (j, float(D), j, float(D)))


def power3(x):
    if x.denominator != 1 or x < 1:
        return None
    m, p = 0, 1
    while p < x:
        m, p = m + 1, 3 * p
    return m if p == x else None


def compact(xs):
    out, i = [], 0
    while i < len(xs):
        k = i
        while k + 1 < len(xs) and xs[k + 1] == xs[k] + 1:
            k += 1
        out.append('%d' % xs[i] if k == i else '%d-%d' % (xs[i], xs[k]))
        i = k + 1
    return ', '.join(out)


if __name__ == '__main__':
    cmd, which = sys.argv[1], sys.argv[2]
    if cmd == 'local':
        local(which)
    elif cmd == 'check':
        sys.exit(1 if check(which) else 0)
    elif cmd == 'forecast':
        forecast(which, sys.argv[3])
    elif cmd == 'pairs':
        pairs(which, sys.argv[3])
