#!/usr/bin/env python3
"""The tapes of NearEnd.v (tape_of), written out from its definitions, against the round model.

Usage: python3 near_end_check.py [levels=4] [pure cycles=1000]
NearEnd.v proves in Coq that one restart adds 1 to the bits of tape_of, for its own copy of the round model's rules.
Here every bit pattern of 0 .. levels full levels, with several gaps and tapes behind them, goes through model.cycle,
which must give the tape of the next pattern; at the top (all bits odd) the walker must leave all bits even. Then the
pure run: from the first restart on which level 0 is full, every tape must begin with a tape_of of one level."""
import sys
import model
sys.set_int_max_str_digits(0)
G = lambda g: [[0, g], [1, 6]]
def stair(N): return [x for k in range(N, 1, -1) for x in G(2 * 4 ** k - 2)] + [list(x) for x in model.E]
def gz(s, N, y, c): return [x for i in range(c) for x in G(2 * 4 ** (N + 1) + (6 * N - 10 + s * 9 * y * 16 ** i) // 5)]
def levels(m):
    """(N, h, w0, d) of levels 0 .. m-1: the group's size from `full`, T1 and w1 from the lemma pass_level"""
    N, T, w = 13, 8684, 57667301; out = []
    for _ in range(m):
        P = 4 ** (N + 1); y = 4 * (N + 10); h = 0
        while 6 * 16 ** (h + 1) * y <= 5 * P - 11 * N - 25: h += 1
        assert 6 * 16 ** h * y <= 5 * P - 11 * N - 25 and P <= 16 * 16 ** h * y          # full N h
        r, q = divmod(16 ** h * y + N, 5); assert q == 0
        T1, q = divmod(8 * P + 30 * N + 82 - 36 * r, 3); assert q == 0
        w1, q = divmod(256 * (4 ** (N - 2) * (15 * (24 * r - 4 * N - 3) - 16 * 4 ** N + 45) + 211) - 54165, 15); assert q == 0
        out.append((N, h, w, T1 - 3 * (2 * N + 3) - 14)); N, T, w = 2 * N + 3, T1, w1
    return out
def tape_of(ls, bits, g, t):
    r = G(1257) + G(8088) + G(6468) + stair(5) if bits[0] else G(1296) + G(8628); d = 0 if bits[0] else 8631
    for (N, h, w, ld), b in zip(ls, bits[1:]):
        r += G((2 * w - N + 15 if b else 2 * w + 2 * N + 39) + d)
        r += gz(-1, N, 4 * (N + 10), h + 1) + stair(N) if b else gz(1, N, 16 * (N + 10), h)
        d = 0 if b else ld
    return r + G(g + d) + t
def plain(r): return [[a, int(b)] for a, b in r]
def inc(b): return [0] + inc(b[1:]) if b and b[0] else [1] + b[1:] if b else []
if __name__ == '__main__':
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 4; K = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    bad = n = 0
    print('odd marks of a full level:', [2 * h + 1 for _, h, _, _ in levels(top)])
    for m in range(top + 1):
        ls = levels(m)
        for g, t in ((11, []), (12, G(1) + G(2)), (12345, G(7) * 3), (3 ** 40, G(2 * 4 ** 9) + model.E + G(50))):
            for x in range(2 ** (m + 1) - 1):
                b = [x >> i & 1 for i in range(m + 1)]
                r, _, _ = model.cycle(tape_of(ls, b, g, t)); n += 1
                if plain(r) != tape_of(ls, inc(b), g, t): bad += 1; print('DIFFERS', m, b, g)
        zero = tape_of(ls, [0] * (m + 1), 1 << 99999, []); r = plain(model.cycle(tape_of(ls, [1] * (m + 1), 1 << 99999, []))[0]); n += 1
        if r[:len(zero) - 2] != zero[:-2]: bad += 1; print('DIFFERS at the top', m)
    print('restarts compared', n, 'levels 0 ..', top)
    pre = [tape_of(levels(1), [a, b], 0, [])[:-2] for a in (0, 1) for b in (0, 1)]
    r = []; first = None; miss = 0
    for k in range(1, K + 1):
        r = plain(model.cycle(r)[0]); ok = any(r[:len(p)] == p for p in pre)
        if ok and first is None: first = k
        if first is not None and not ok: miss += 1
    print('pure run: level 0 full from cycle', first, 'to', K, '- tapes that do not begin with a tape_of:', miss)
    print('ALL MATCH' if not bad and first and not miss else 'MISMATCH')
