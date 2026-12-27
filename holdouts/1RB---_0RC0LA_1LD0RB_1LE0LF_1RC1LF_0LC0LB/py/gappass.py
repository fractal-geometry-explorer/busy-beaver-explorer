#!/usr/bin/env python3
"""The table of 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB as one map on a list of gaps, and a fast run of it.

Four holdouts have this table and differ only in the state they start in (A, C, D or E).  Whenever the head reaches a
new cell at the right end in state B, the tape is a row of single ones separated by gaps of zeros: a gap 3 with the head
on it, then a list of gaps.  Between two such visits the head makes one pass over the list (`one_pass`).
A list is kept as a stack of runs [gap, how many], the gaps nearest to the head at the end of the Python list.

    python3 py/gappass.py check [SEED]           the rules against the machine on 40,000 short lists, and `advance` on random lists
    python3 py/gappass.py direct A|C|D|E [STEPS] the fast run against the direct run from blank tape, visit by visit
    python3 py/gappass.py run A|C|D|E [SECONDS]  the fast run; prints its progress
    python3 py/gappass.py collapses A|C|D|E [N]  the collapses ahead after N jumps, by the drain law (cmargins.py)
    python3 py/gappass.py probe A|C|D|E M [N]    N runs with M neighbouring far digits cut down to 0 to 8 gaps
"""
import itertools
import os
import random
import sys
import time

sys.setrecursionlimit(10 ** 6)
STARTS = {'A': [3, 1, 0], 'C': [1, 0], 'D': [1, 1, 1, 1, 0], 'E': [1, 0, 1, 1, 0]}     # the first visits, after 48, 24, 58 and 55 steps
TABLE = {}
for _q, _s in enumerate('1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB'.split('_')):
    for _b in (0, 1):
        _t = _s[3 * _b:3 * _b + 3]
        TABLE['ABCDEF'[_q], _b] = None if '-' in _t else (int(_t[0]), 1 if _t[1] == 'R' else -1, _t[2])


class Halt(Exception):
    pass


# ---- the machine itself

def visits(tape, head, state, limit):
    """the lists at the visits: head on a new cell at the right end in state B, two zeros and a one left of it"""
    t, h, q, hi = dict(tape), head, state, head
    for k in range(limit):
        r = TABLE[q, t.get(h, 0)]
        if r is None:
            raise Halt
        t[h] = r[0]
        h += r[1]
        q = r[2]
        if h > hi:
            hi = h
            if q == 'B':
                ones = sorted((p for p, v in t.items() if v), reverse=True)
                if ones and ones[0] == h - 3:
                    yield k + 1, [a - b - 1 for a, b in zip(ones, ones[1:])]


def machine_pass(z):
    """one pass by the machine: (kind, new list)"""
    tape, p = {-3: 1}, -3
    for s in z:
        p -= s + 1
        tape[p] = 1
    y = next(visits(tape, 0, 'B', 10 ** 7))[1]
    return (0, y[1:]) if y[0] == 3 else (1, y[3:])


# ---- the rules

def push(L, v, c):
    if c > 0:
        if L and L[-1][0] == v:
            L[-1][1] += c
        else:
            L.append([v, c])


def rle(z):
    L = []
    for v in reversed(z):
        push(L, v, 1)
    return L


def flat(L):
    return [v for v, c in reversed(L) for _ in range(c)]


def pop(L):
    v = L[-1][0]
    L[-1][1] -= 1
    if not L[-1][1]:
        L.pop()
    return v


def one_pass(L):
    """One pass, in place.  Kind 0 (S): the list in front gets a 3.  Kind 1 (F): it gets 1, 1, 1.  `out` holds what the way back does."""
    out = []

    def less_one():     # the pass goes on over the rest with its first gap one smaller; the only place where the machine halts
        if L:
            s = pop(L)
            if s == 0:
                raise Halt
            push(L, s - 1, 1)

    def put(*gaps):
        for v in reversed(gaps):
            push(L, v, 1)

    while True:
        if not L:
            k = 1
            put(1, 0)
            break
        v, c = L[-1]
        if v == 3:
            L.pop()
            out.append((3, c))
        elif v == 5:
            L.pop()
            out.append((1, 3 * c))
        elif v == 1:
            k = 0
            pop(L)
            if L:
                push(L, pop(L) + 2, 1)
            break
        elif v >= 6:
            k = 1
            pop(L)
            put(1, 0, v - 6)
            break
        elif v == 4:
            pop(L)
            out.append((1, 3))
            less_one()
        elif v == 0:
            pop(L)
            if not L:
                k = 0
                put(1, 0)
                break
            s = pop(L)
            if s >= 2:
                k = 0
                put(1, 0, s - 2)
                break
            if s == 0:
                less_one()
            out.append('swap')
        else:           # v == 2
            pop(L)
            if not L:
                k = 0
                put(5, 1, 0)
                break
            s = pop(L)
            if s == 1:
                k = 0
                put(3, 0)
                break
            if s >= 6:
                k = 0
                put(5, 1, 0, s - 6)
                break
            if s >= 4:
                if s == 4:
                    less_one()
                out += [(5, 1), 'swap']
            elif s == 3:
                out.append('two three')
            elif s == 2:
                out.append('two two')
                push(L, 2, 1)
            else:       # 2, 0
                if not L or L[-1][0] >= 4:
                    k = 1
                    put(*((3, 0, pop(L) - 4) if L else (3, 0)))
                    break
                t = pop(L)
                if t in (0, 2):
                    less_one()
                out += [(5, 1)] if t < 2 else [(3, 1), (1, 2)]
    for e in reversed(out):
        if e == 'swap':
            k = 1 - k
            if k == 0:
                push(L, 1, 3)
        elif e == 'two three':
            put(*((5, 3) if k else (3, 0, 1)))
            k = 0
        elif e == 'two two':
            put(*((5,) if k else (3, 0, pop(L) - 2)))
            k = 0
        else:
            push(L, *e)
    return k


# ---- many passes at once

def zero_phase(L):
    """one of the three phases of the layer 1, 0, 1, 3^m: in three passes m drops by one and the front gets a 3"""
    v = [tuple(e) for e in L[:-5:-1]]
    for head in ([(1, 1), (0, 1), (1, 1)], [(2, 1), (1, 1)], [(0, 1)]):
        if v[:len(head)] == head:
            v = v[len(head):]
            return bool(v) and v[0][0] == 3 and v[0][1] >= 4
    return False


def regular(L):
    """as long as this holds, every third pass gives a 3 to the front"""
    if not L:
        return False
    v, c = L[-1]
    m = L[-2] if len(L) > 1 else (None, 0)
    return zero_phase(L) or (v, c) == (1, 3) or (v, c) == (1, 1) and m[0] == 3 and m[1] >= 2 or (v, c) == (5, 1) and m[0] == 3


def strip(L):
    return L.pop()[1] if L and L[-1][0] == 3 else 0


def advance(L, N=None, reg=False):
    """Up to N passes, or up to and including the first one of kind F.
    Returns (passes, gaps 3 given to the front, last pass of kind F?, gaps 3 that a layer in front needs)."""
    done, c, need = 0, strip(L), 0
    while N is None or done < N:
        t = L[-1] if L else None
        if t == [1, 1] and len(L) > 1 and L[-2][0] == 3 and L[-2][1] >= 2 and (N is None or N - done >= 3):
            # the layer 1, 3^m, z: three passes are one pass over z
            m = L[-2][1]
            del L[-2:]
            room = None if N is None else (N - done) // 3
            q = 3 * (m - 2) // 2 + 1
            d, a, f, e = advance(L, q if room is None else min(q, room), True)
            if d == 0:
                d, a, f, e = advance(L, m - 1 if room is None else min(m - 1, room))
            assert e <= m
            s = d - f
            push(L, 3, m + a - s)
            L.append([1, 1])
            if s:
                need = max(need, 2 * s + 1 + done - c)
            c += s
            done += 3 * s
            if f:
                m = L[-2][1]
                del L[-2:]
                push(L, 3, m - 1)
                push(L, 1, 3)
                return done + 2, c, 1, max(need, 2 + done - c)
            if s:
                continue
        if t == [1, 1] and len(L) >= 4 and L[-2] == [0, 1] and L[-3] == [1, 1] and L[-4][0] == 3 and L[-4][1] >= 4:
            q = L[-4][1] - 2
            if N is not None:
                q = min(q, (N - done) // 3)
            if q > 0:
                L[-4][1] -= q
                need = max(need, 2 * q + done - c)
                c += q
                done += 3 * q
                continue
        if reg and not regular(L):
            break
        need = max(need, 1 + done - c)
        k = one_pass(L)
        done += 1
        if k:
            return done, c, 1, need
        c += strip(L)
    return done, c, 0, need


def jump(L):
    """all passes up to the next one of kind F, in place; returns their number"""
    n = strip(L)
    d, c, _, _ = advance(L)
    push(L, 3, n + d - 1 + c)
    push(L, 1, 3)
    return d


def digits(L):
    """the runs of 3 from the far end"""
    return [c for v, c in L if v == 3 and c > 3]


# ---- commands

def check(seed):
    n = halts = 0
    for size in range(7):
        for z in itertools.product(range(8 if size < 6 else 5), repeat=size):
            if size == 6 and sum(p * v for p, v in zip((1, 3, 9, 27, 81, 243), z)) % 4:
                continue
            res = []
            for f in (machine_pass, lambda z: (lambda L: (one_pass(L), flat(L)))(rle(z))):
                try:
                    res.append(f(list(z)))
                except Halt:
                    res.append('halt')
            assert res[0] == res[1], (z, res)
            n += 1
            halts += res[0] == 'halt'
    print(n, 'lists: one pass agrees with the machine;', halts, 'of them halt')
    r = random.Random(seed)
    n = halts = 0
    while n < 1500:
        z = []
        for _ in range(r.randrange(1, 5)):
            z += r.choice(([1], [1] * 3, [5], [0, 1], [4, 1], [1, 0, 1], [1, 0, 1], [0], [2, 1])) + [3] * r.choice((0, 1, 3, 6, 12, 20))
        z += r.choice(([], [0], [2], [4], [1, 1, 1, 1, 0], [1, 0]))
        L = rle(z)
        try:
            d, c, f, _ = advance(L, 40)
        except Halt:
            halts += 1
            continue
        y = [3, 3, 3] + z
        for i in range(d):
            k, y = machine_pass(y)
            assert k == (f and i == d - 1)
            y = ([1, 1, 1] if k else [3]) + y
        assert y == ([1, 1, 1] if f else []) + [3] * (3 + d - f + c) + flat(L), z
        n += 1
    print(n, 'random lists: up to 40 passes at once agree with the machine (%d more halted)' % halts)


def direct(q, steps):
    seen = {tuple(z): k for k, z in visits({}, 0, q, steps)}
    L = rle(STARTS[q])
    n, k = 0, 0
    while True:
        k = seen.get(tuple(flat(L)))
        if k is None:
            break
        last = k
        n += 1
        jump(L)
    print('start %s: the first %d jumps land on visits of the direct run, the last one at step %d of %d' % (q, n, last, steps))


def run(q, seconds):
    L, t0, n, passes = rle(STARTS[q]), time.time(), 0, 1
    while time.time() - t0 < seconds:
        passes = max(jump(L), passes)
        n += 1
        if n % 500 == 0:
            print('%d jumps, 10^%.0f steps, %d entries, %.0f s; far end %s' % (
                n, 2 * 0.30103 * passes.bit_length(), len(L), time.time() - t0, L[:7]), flush=True)


def collapses(q, n):
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD', 'py'))
    import cmargins as M
    L, old = rle(STARTS[q]), []
    for _ in range(n):
        jump(L)
    while True:         # two visits one period apart
        jump(L)
        if L[:2] == [[0, 1], [1, 4]]:
            new = digits(L)
            k = 0
            while k < min(len(old), len(new)) and old[k] - new[k] == M.drain(k):
                k += 1
            if k > len(new) - 20:
                break
            old = new
    k -= 40             # the newest digits run out at once and say nothing
    ev = M.run(new[:k])[3]
    mids = sorted((e['margin'], e['k'], e['t']) for e in ev if e['kind'] == 'mid')
    fars = [e for e in ev if e['kind'] == 'far' and e['margin'] is not None]
    print('start %s, %d jumps: the far %d of %d digits lose 6*3^j per period; %d collapses ahead among them' % (q, n, k, len(new), len(ev)))
    print('  smallest margins in the middle: ' + ', '.join('%s (place %d, period %s)' % (M.fmt(m), j, M.fmt(t)) for m, j, t in mids[:3]))
    if fars:
        print('  far end: next at period %s; the new top digit has at least %s' % (M.fmt(fars[0]['t']), M.fmt(min(e['margin'] for e in fars))))


def probe(q, m, runs):
    r, L, states, halts = random.Random(m), rle(STARTS[q]), [], 0
    for i in range(120):
        jump(L)
        if i >= 80:
            states.append([list(e) for e in L])
    for _ in range(runs):
        S = r.choice(states)
        big = [i for i, (v, c) in enumerate(S) if v == 3 and c > 50]
        j = r.randrange(min(4, len(big) - m - 2))
        L = []
        for i, (v, c) in enumerate(S):
            push(L, v, r.randrange(9) if i in big[j:j + m] else c)
        try:
            for _ in range(90):
                jump(L)
        except Halt:
            halts += 1
    print('start %s: %d runs with %d neighbouring digits of 0 to 8 gaps, 90 jumps each: %d halt' % (q, runs, m, halts))


if __name__ == '__main__':
    a = sys.argv[1:] or ['check']
    if a[0] == 'check':
        check(int(a[1]) if len(a) > 1 else 1)
    elif a[0] == 'direct':
        direct(a[1], int(float(a[2])) if len(a) > 2 else 4 * 10 ** 6)
    elif a[0] == 'run':
        run(a[1], float(a[2]) if len(a) > 2 else 40)
    elif a[0] == 'collapses':
        collapses(a[1], int(a[2]) if len(a) > 2 else 4000)
    elif a[0] == 'probe':
        probe(a[1], int(a[2]), int(a[3]) if len(a) > 3 else 300)
