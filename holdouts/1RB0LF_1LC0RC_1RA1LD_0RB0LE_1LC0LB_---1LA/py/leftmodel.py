#!/usr/bin/env python3
"""1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: the digit model of lean/Model.lean as a program, and what can happen at the left end.

A tape at a sample (state A on the last 1) is (z, digits, top), digits listed from the right, runs counted in pairs of words, as in
lean/Model.lean.  carry(digits, top) is one sweep.

  leftmodel.py check SEED N    N random tapes, up to 200 sweeps each, compared cell by cell with the machine itself
  leftmodel.py blocks          small digits behind a digit that never runs out: which ones reach the shape where the model stops
  leftmodel.py cycles          the exact changes from one overflow to the next, as in lean/Cycle.lean and lean/Stall.lean
  leftmodel.py gap             which runs 0, b, c, d at the left end lead to that shape
  leftmodel.py halts           such tapes run by the machine itself (compiles ../c/direct.c)
"""
import itertools
import os
import random
import subprocess
import sys
import tempfile
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
TABLE = {'A': ((1, -1, 'B'), (0, 1, 'F')), 'B': ((1, 1, 'C'), (0, -1, 'C')), 'C': ((1, -1, 'A'), (1, 1, 'D')),
         'D': ((0, -1, 'B'), (0, 1, 'E')), 'E': ((1, 1, 'C'), (0, 1, 'B')), 'F': (None, (1, 1, 'A'))}  # +1 is left
WALL = {'w0': '01111', 'w1': '0011', 'w2': '011110110011', 'w3': '00110011', 'U': '01100011', 'T': '0111', 'S': '01'}
END = {'s': '01', 'v': '011001111', 'u': '0001111'}
STUCK = ('stuck',)


def cells(z, l, t):
    """The cells left of the head, nearest first."""
    s = '101' + '011' * (2 * z + 1) + ''.join(WALL[k] + '011' * (2 * c + (k == 'w0')) for k, c in l)
    return s + (END[t[0]] if t[0] in END else WALL[t[0]] + '011' * t[1])


# An answer is ('ok', digits, top, d), ('ab', m), ('ov', p, digits, top) or STUCK, as in lean/Model.lean.

def carry_top(t):
    if t[0] == 's': return 'ab', 0
    if t[0] == 'v': return 'ab', 3
    if t[0] == 'u': return STUCK
    k, n = t
    if k == 'w0': return ('ab', 1) if n == 0 else ('ok', [], ('w1', n - 1), False)
    if k == 'w1':
        return ('ok', [('w0', 0)], ('s',), True) if n == 0 else ('ok', [], ('w0', 1) if n == 1 else ('w2', n - 2), True)
    if k == 'w2': return 'ok', [], ('w3', n), False
    return ('ov', n // 2 + 1, [], ('s',)) if n % 2 == 0 else ('ok', [('w0', n // 2 + 1)], ('s',), True)


def pass3(c, r):
    if r[0] == 'ok': return 'ok', [('w0', c if r[3] else c + 1)] + r[1], r[2], True
    if r[0] == 'ab': return 'ok', [], ('w0', 2 * c + r[1] + 2), True
    if r[0] == 'ov': return 'ov', c, [('U', r[1])] + r[2], r[3]
    return STUCK


def pass_ts(wall, d, c, r):
    if r[0] == 'ok' and not r[3]: return 'ok', [(wall, c)] + r[1], r[2], d
    if r[0] == 'ab' and 2 * c + r[1] > 0: return 'ok', [], (wall, 2 * c + r[1] - 1), d
    return STUCK


def carry(l, t):
    if not l: return carry_top(t)
    (k, c), m = l[0], l[1:]
    if k == 'w0': return 'ok', [('w1', c)] + m, t, False
    if k == 'w2': return 'ok', [('w3', c)] + m, t, False
    if k == 'U': return 'ok', [('T', c)] + m, t, False
    if k == 'w3': return pass3(c, carry(m, t))
    if k == 'T': return pass_ts('w1', False, c, carry(m, t))
    if k == 'S': return ('ok', [], ('v',), True) if (c, m, t) == (0, [], ('w0', 0)) else STUCK
    if c: return 'ok', [('w2', c - 1)] + m, t, True
    if not m:
        if t[0] == 's': return 'ov', 0, [], ('w0', 0)
        if t[0] == 'v': return 'ok', [('w0', 0)], ('u',), True
        if t[0] == 'u': return 'ok', [], ('w0', 3), True
        k, n = t
        if k == 'w0': return 'ok', [], ('w0', n + 2), True
        if k == 'w1': return carry_top(('w3', n))
        if k == 'w2': return 'ok', [('w0', 1)], ('w1', n), True
        return pass3(0, carry_top(('w1', n)))
    (x, s), q = m[0], m[1:]
    if x == 'w0': return 'ok', [('w0', s + 1)] + q, t, True
    if x == 'w1': return pass3(s, carry(q, t))
    if x == 'w2': return 'ok', [('w0', 1), ('w1', s)] + q, t, True
    if x == 'w3': return pass3(0, carry([('w1', s)] + q, t))
    if x == 'T': return 'ok', [('w0', 0), ('S', s)] + q, t, True
    if x == 'S': return pass_ts('w2', True, s, carry(q, t))
    return STUCK


def step(z, l, t):
    """The next sample, or None."""
    r = carry(l, t)
    if r[0] == 'ok': return z + (not r[3]), r[1], r[2]
    if r[0] == 'ov' and z: return 0, [('w3', z - 1), ('U', r[1])] + r[2], r[3]
    return None


def machine(s, times):
    """The machine itself from the cells s, until A stands on a 1 at the right end again, `times` times."""
    t = [1] + [int(c) for c in s]; i = 0; q = 'A'
    while True:
        if i >= len(t): t.append(0)
        if i < 0: t.insert(0, 0); i = 0
        a = TABLE[q][t[i]]
        if a is None: return None
        t[i], m, q = a; i += m
        if q == 'A' and i == 0 and t[0] == 1:
            times -= 1
            if times == 0: return ''.join(map(str, t[1:])).rstrip('0')


def check(seed, count):
    rnd = random.Random(seed); n = Counter()
    run = lambda: rnd.choice([0, 0, 1, 2, 3, rnd.randint(0, 12)])
    for _ in range(count):
        l = [(rnd.choice(['w0', 'w1', 'w2', 'w3']), run()) for _ in range(rnd.randint(1, 4))]
        if rnd.random() < .3: l, t = l + [('S', 0)], ('w0', 0)
        else: t = rnd.choice([(k, rnd.randint(0, 6)) for k in ('w0', 'w1', 'w2', 'w3')] + [('s',), ('v',), ('u',)])
        x = (rnd.randint(0, 4), l, t)
        for _ in range(200):
            y = step(*x)
            if y is None: n['stopped'] += 1; break
            s = cells(*x)
            # an overflow is seen as up to three visits to the right end
            outs = [machine(s, j) for j in ((1,) if carry(*x[1:])[0] == 'ok' else (1, 2, 3))]
            if cells(*y) not in outs: print('DIFFERENT', x, y); return 1
            n['sweeps'] += 1; x = y
            if sum(c for _, c in x[1]) > 200: break
    print('%d sweeps equal, %d tapes ended in a shape the model leaves out' % (n['sweeps'], n['stopped']))
    return 0


def top_of(run): return ('w0', 0) if run == 0 else ('s',)


def feed(runs):
    """Digits as an overflow leaves them (runs from the left end), fed with carries until the next overflow."""
    l, t = [('U', c) for c in reversed(runs)], top_of(runs[0])
    while True:
        r = carry(l, t)
        if r[0] != 'ok': return r[0]
        l, t = r[1], r[2]


def blocks():
    for size, m in ((1, 60), (2, 20), (3, 13)):
        stuck = [u for u in itertools.product(range(m), repeat=size) if feed(u) == 'stuck']
        print('%d digits, runs below %d: %d of %d stop' % (size, m, len(stuck), m ** size))
        if stuck: print('  third run 1 and first run not 0 in all of them, and only then:',
                        set(stuck) == {(a, b, 1) for a in range(1, m) for b in range(m)})
    n = Counter((c, feed((a, b, 9, c))) for a in range(6) for b in range(20, 26) for c in range(8))
    print('4 digits, second run 20 to 25, third run 9, by fourth run:', dict(sorted(n.items())))


def shape(runs, overflows):
    """Follow such digits over some overflows: (overflows done, digits from the S on) where the model stops, else None."""
    l, t = [('U', c) for c in reversed(runs)], top_of(runs[0])
    for n in range(overflows):
        while True:
            r = carry(l, t)
            if r[0] != 'ok': break
            l, t = r[1], r[2]
        if r[0] == 'stuck': return n, l[next(i for i, x in enumerate(l) if x[0] == 'S'):]
        l, t = [('U', r[1])] + r[2], r[3]
    return None


def gap():
    for b in range(6):
        found = [(d, shape([0, b, 100, d], 3 + b // 2)) for d in range(1, 400)]
        print('b = %d: S at the left end for d =' % b, [d for d, s in found if s and len(s[1]) == 1],
              ' S further inside for d =', [d for d, s in found if s and len(s[1]) > 1])


def lose(m, runs):
    return [c - m * 4 ** (len(runs) - 1 - i) // 2 for i, c in enumerate(runs)]


def cycles(count=60):
    """cycle, merge_cycle and stall_cycle of the Lean files on random tapes (runs from the right), sweep by sweep."""
    rnd = random.Random(1); some = lambda n, a, b: [rnd.randint(a, b) for _ in range(rnd.randint(0, n))]
    tape = lambda z, runs: (0, [('w3', z)] + [('U', c) for c in runs] + [('U', 0)], ('w0', 0))
    done = Counter()
    while min(done[k] for k in ('none', 'first', 'second')) < count:
        kind = rnd.choice(['none', 'first', 'second'])
        before, after, z, d = some(1, 9000, 9900), some(2, 40, 90), 20000, rnd.randint(40, 90)
        m = 4 * 4 ** len(after)
        if kind == 'none':
            n, mid, new = 4 * m, [d], [d - m // 2]
        elif kind == 'first':
            r = 2 * rnd.randint(1, 15)
            if r >= 2 * m: continue
            n, mid, new = 4 * m + 6 * r + 2, [r, d], [d + 1 - m // 2]
        else:
            h, e = rnd.randint(2, 30), rnd.randint(0, 20)
            w, i, g = {1: (6, 0, 2), 2: (6, 3, 2), 3: (20, 2, 0), 0: (16, 1, 0)}[h % 4]
            if h + i > 4 * m: continue
            r, c = 2 * h - 1, (h - 1) // 2 + 1 + e
            n, mid, new = 8 * r + 3 + 6 * e + w + 4 * m - h - i, [r, c, d], [d + g - m // 2]
        total = n * 4 ** len(before)
        x = tape(z, before + mid + after)
        for _ in range(4 * total + 1): x = step(*x)
        if x != tape(2 * total - 1, [z + 1 - total // 2] + lose(n, before) + new + lose(4, after)):
            print('DIFFERENT', kind, before, mid, after); return 1
        done[kind] += 1
    print('all equal:', dict(sorted(done.items())))
    return 0


def halts():
    exe = os.path.join(tempfile.mkdtemp(), 'direct')
    subprocess.run(['gcc', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'direct.c')], check=True)
    n = Counter()
    for a, b, behind, front in itertools.product(range(7), (2, 3, 5, 8), (None, 0, 2, 7), ([], [60], [60, 50], [31, 40, 50])):
        runs = front + [1, b, a] + ([] if behind is None else [behind])
        s = cells(0, [('w3', 6 * b + 20)] + [('U', c) for c in runs], top_of(runs[-1]))
        out = subprocess.run([exe, s, '60000000'], capture_output=True, text=True, check=True).stdout.split()[0]
        n[('the run 1 is third from the left end' if behind is None else 'it is fourth',
           'last run 0' if runs[-1] == 0 else 'last run not 0', '%d digits in front' % len(front), out)] += 1
    for k in sorted(n): print(n[k], *k, sep=', ')


if __name__ == '__main__':
    if sys.argv[1:2] == ['check']: sys.exit(check(int(sys.argv[2]), int(sys.argv[3])))
    elif sys.argv[1:] == ['blocks']: blocks()
    elif sys.argv[1:] == ['cycles']: sys.exit(cycles())
    elif sys.argv[1:] == ['gap']: gap()
    elif sys.argv[1:] == ['halts']: halts()
    else: sys.exit(__doc__)
