"""Carry streams in compressed form, and the words of the wall as transducers on them (24 December 2026).

A stream is an eventually periodic word u v v v ... of carry symbols.  In the later rounds of the countdown v has
more than 10^10 symbols, but few different pieces.  c/streams.cpp stores equal pieces once; class Level
answers the same questions as the plain class in slowcounter.py: how many carries must enter a word for k to leave
it, how many have left it and which form the word has after n.

usage: python3 streams.py        (test against the plain class on random tables, a few seconds)
"""
import ctypes
import os
import subprocess
import sys
import tempfile

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SRC, SO = os.path.join(HERE, '../c/streams.cpp'), os.path.join(tempfile.gettempdir(), 'streams_114265.so')
if not os.path.exists(SO) or os.path.getmtime(SO) < os.path.getmtime(SRC):
    subprocess.run(['g++', '-O2', '-shared', '-fPIC', '-o', SO, SRC], check=True)
_c = ctypes.CDLL(SO)
P, U32, U64, I = ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint64, ctypes.c_int
for name, res, args in (
        ('st_new', P, []), ('st_free', None, [P]), ('st_nodes', U64, [P]), ('st_len', U64, [P, U32]),
        ('st_cat', U32, [P, U32, U32]), ('st_cut', U32, [P, U32, U64, I]), ('st_base', U32, [P, U32]),
        ('st_word', U32, [P, P, U64]), ('st_read', None, [P, U32, P]), ('st_first', I, [P, U32, P, P]),
        ('lv_new', I, [P, U32, U32, P, P]), ('lv_run', U32, [P, I, U32, U32, P, P]), ('lv_done', None, [P, I]),
        ('lv_free', None, [P, I]), ('fr_new', P, []), ('fr_free', None, [P]), ('fr_close', U32, [P, P]),
        ('lv_part', U64, [P, I, U32, U32, U64, P]), ('lv_place', U64, [P, I, U32, U32, U64])):
    f = getattr(_c, name)
    f.restype, f.argtypes = res, args
NONE = 65535
SHORT = 200000                  # periods up to this length are written out and reduced to their least period


def _p(a):
    return a.ctypes.data_as(P)


def least_period(w):
    n, pi, k = len(w), [0] * len(w), 0
    for i in range(1, n):
        while k and w[i] != w[k]:
            k = pi[k - 1]
        k += w[i] == w[k]
        pi[i] = k
    p = n - pi[-1]
    return n if n % p else p


class Store:
    def __init__(s):
        s.h = P(_c.st_new())

    def __del__(s):
        h, s.h = s.h, None
        _c.st_free(h)

    def len(s, x):
        return _c.st_len(s.h, x)

    def cat(s, *xs):
        r = 0
        for x in xs:
            r = _c.st_cat(s.h, r, x)
        return r

    def word(s, symbols):
        a = np.asarray(symbols, np.uint16)
        return _c.st_word(s.h, _p(a), len(a))

    def read(s, x):
        a = np.empty(s.len(x), np.uint16)
        _c.st_read(s.h, x, _p(a))
        return a

    def reduce(s, v):
        """A shorter period of the same periodic word, where one is easy to find."""
        while v and _c.st_base(s.h, v) != v:
            v = _c.st_base(s.h, v)
        if 1 < s.len(v) <= SHORT:
            w = s.read(v).tolist()
            p = least_period(w)
            if p < len(w):
                v = s.word(w[:p])
        return v

    def drop(s, u, v, j):
        """The stream u v v v ... without its first j symbols."""
        if j <= s.len(u):
            return _c.st_cut(s.h, u, j, 1), v
        r = (j - s.len(u)) % s.len(v)
        return 0, s.cat(_c.st_cut(s.h, v, r, 1), _c.st_cut(s.h, v, r, 0))

    def first(s, u, v):
        """{symbol: first place (0-based)} in u v v v ..."""
        sym, pos, d = np.empty(65536, np.uint16), np.empty(65536, np.uint64), {}
        for x, off in ((u, 0), (v, s.len(u))):
            for i in range(_c.st_first(s.h, x, _p(sym), _p(pos))):
                d.setdefault(int(sym[i]), int(pos[i]) + off)
        return d


class Level:
    """One word as a finite transducer (table (carry, word) -> (word, carry)), fed by u v v v ..."""

    def __init__(s, S, tab, word, u, v):
        ws = sorted({w for _, w in tab} | {w for w, _ in tab.values()})
        ns, nc = len(ws), max(ord(c) - 0x4e00 for c, _ in tab) + 1
        num = {w: i for i, w in enumerate(ws)}
        nxt, out = np.zeros(nc * ns, np.uint16), np.full(nc * ns, NONE, np.uint16)
        for (c, w), (w2, c2) in tab.items():
            k = (ord(c) - 0x4e00) * ns + num[w]
            nxt[k] = num[w2]
            if c2:
                out[k] = ord(c2) - 0x4e00
        s.S, s.words, s.u, s.v, s.lu, s.lv, s.d = S, ws, u, v, S.len(u), S.len(v), num[word]
        s.id = _c.lv_new(S.h, nc, ns, _p(nxt), _p(out))
        fu, fv = P(_c.fr_new()), P(_c.fr_new())
        st, s.npre = s._run(s.d, u, fu)
        seen, s.seq, x = {}, [], st
        while x not in seen:                    # the states at the starts of the copies of v
            seen[x] = len(s.seq)
            e, m = s._part(x, v, s.lv)
            s.seq.append((x, m))
            x = e
        s.c0 = seen[x]
        for i, (x, m) in enumerate(s.seq):
            s._run(x, v, fu if i < s.c0 else fv)
        _c.lv_done(S.h, s.id)
        s.cyc = len(s.seq) - s.c0
        s.per = sum(m for _, m in s.seq[s.c0:])
        s.dead = s.per == 0
        s.out = (_c.fr_close(S.h, fu), S.reduce(_c.fr_close(S.h, fv)))
        _c.fr_free(fu)
        _c.fr_free(fv)

    def __del__(s):
        if s.S.h:                               # at the end of the program the store may be gone first
            _c.lv_free(s.S.h, s.id)

    def _run(s, st, x, f):
        c = U64()
        e = _c.lv_run(s.S.h, s.id, st, x, f, ctypes.byref(c))
        return e, c.value

    def _part(s, st, x, n):
        e = U32()
        c = _c.lv_part(s.S.h, s.id, st, x, n, ctypes.byref(e))
        return e.value, c

    def _at(s, n):
        if n <= s.lu:
            return s._part(s.d, s.u, n)
        q, r = divmod(n - s.lu, s.lv)
        i = q if q < s.c0 else s.c0 + (q - s.c0) % s.cyc
        tot = s.npre + sum(m for _, m in s.seq[:min(i, s.c0)])
        if q >= s.c0:
            tot += (q - s.c0) // s.cyc * s.per + sum(m for _, m in s.seq[s.c0:i])
        st, m = s._part(s.seq[i][0], s.v, r)
        return st, tot + m

    def state_after(s, n):
        return s.words[s._at(n)[0]]

    def outputs_after(s, n):
        return s._at(n)[1]

    def inputs_for(s, k):
        if k <= s.npre:
            return _c.lv_place(s.S.h, s.id, s.d, s.u, k)
        k -= s.npre
        base = s.lu
        for st, m in s.seq[:s.c0]:
            if k <= m:
                return base + _c.lv_place(s.S.h, s.id, st, s.v, k)
            k -= m
            base += s.lv
        assert s.per, 'no more carries pass'
        q, k = divmod(k - 1, s.per)
        base += q * s.lv * s.cyc
        k += 1
        for st, m in s.seq[s.c0:]:
            if k <= m:
                return base + _c.lv_place(s.S.h, s.id, st, s.v, k)
            k -= m
            base += s.lv


class Shift:
    """Pseudo-level that drops the first j symbols of a stream (for a far part learned later)."""
    dead = False

    def __init__(s, S, j, u, v):
        s.j, s.out = j, S.drop(u, v, j)

    def outputs_after(s, n):
        return max(0, n - s.j)

    def inputs_for(s, k):
        return k + s.j

    def state_after(s, n):
        return ''


def symbol(S, u, v, m):
    """The m-th symbol (from 1) of u v v v ..."""
    if m <= S.len(u):
        x, i = u, m
    else:
        x, i = v, (m - S.len(u) - 1) % S.len(v) + 1
    return int(S.read(_c.st_cut(S.h, _c.st_cut(S.h, x, i, 0), i - 1, 1))[0])


def test():
    import random
    sys.path.insert(0, HERE)
    import slowcounter as sc
    rng, sym, n = random.Random(5), (lambda i: chr(0x4e00 + i)), 0
    for tr in range(400):
        S, k, ws = Store(), rng.randint(1, 4), ['0110', '1110'][:rng.randint(1, 2)]
        tab = {(sym(c), w): (rng.choice(ws), rng.choice([''] + [sym(i) for i in range(4)])) for c in range(k) for w in ws}
        u = [rng.randrange(k) for _ in range(rng.choice([rng.randint(0, 7), 500]))]
        v = [rng.randrange(k) for _ in range(rng.choice([rng.randint(1, 9), 700]))]
        j, full = rng.randrange(3000), u + v * 6000
        su, sv = S.drop(S.word(u), S.word(v), j)
        fu, fv = (u[j:], v) if j <= len(u) else ([], full[j:j + len(v)])
        assert S.read(su).tolist() == fu and S.read(sv).tolist() == fv
        assert all(symbol(S, su, sv, m) == (fu + fv * 3)[m - 1] for m in range(1, len(fu) + 2 * len(fv), 7))
        assert S.first(su, sv) == {c: (fu + fv).index(c) for c in set(fu + fv)}
        a = sc.Level(tab, ws[0], ''.join(map(sym, fu)), ''.join(map(sym, fv)))
        b = Level(S, tab, ws[0], su, sv)
        assert a.dead == b.dead
        for m in list(range(40)) + [rng.randrange(5000) for _ in range(20)] + [10 ** 40 + rng.randrange(10 ** 6) for _ in range(5)]:
            assert a.state_after(m) == b.state_after(m) and a.outputs_after(m) == b.outputs_after(m)
            if not a.dead and m:
                assert a.inputs_for(m) == b.inputs_for(m)
            n += 1
    print(f'compressed streams agree with the plain class on {n:,} questions')


if __name__ == '__main__':
    test()
