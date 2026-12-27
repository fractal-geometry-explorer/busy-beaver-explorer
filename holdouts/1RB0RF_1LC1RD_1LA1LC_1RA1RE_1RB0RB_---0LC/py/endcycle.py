#!/usr/bin/env python3
"""Check the numbers of lean/Cycle.lean by direct simulation (about 3 s).

  endcycle.py check   run the cycle from endWord, and from endWord followed by exitWord, cell by cell
  endcycle.py halt    run haltWord of lean/CycleHalt.lean to its halt and compare its last visits with the cycle's
  endcycle.py word    print the end word (493 cells known at the arrival) as it stands 19 steps later (input of c/rightside.c)
  endcycle.py list    print the list `settled`, leftmost element first (input of c/escape.cpp)
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(HERE, '..', 'lean', 'Cycle.lean')).read()
MACHINE = '1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC'


def const(name):
    body = re.search(r'def %s : [^\n]*:=\n(.*?)\]\n' % name, SRC, re.S).group(1)
    n = list(map(int, re.findall(r'\d+', body)))
    return n if name == 'settled' else list(zip(n[::2], n[1::2]))


def cells(S, t, r, fr):
    """Left part and right part of the tape of a stack configuration (S nearest the head first)."""
    left = '1' * 9 + '0' + ''.join('1' * (3 * k + 2) + '0' for k in reversed(S)) + '1' * (3 * t + 1)
    return left, '0' * (3 * r + 2) + ''.join('1' * (3 * j + 4) + '0' * (3 * q + 2) for j, q in fr)


def run(left, right, stop):
    """Run from D between left and right until stop(...); None if the head leaves the word or the machine halts."""
    T = {}
    for s, row in enumerate(MACHINE.split('_')):
        for b in (0, 1):
            e = row[3 * b:3 * b + 3]
            T[s, b] = None if e[0] == '-' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    tape = {i: int(c) for i, c in enumerate(left + right)}
    end, h, s, k, lo = len(left + right), len(left), 3, 0, 0
    while h < end and not stop(k):
        e = T[s, tape.get(h, 0)]
        if e is None:
            return None
        tape[h] = e[0]; h += e[1]; s = e[2]; k += 1; lo = min(lo, h)
    return k, 'ABCDEF'[s], h, lo, ''.join(str(tape.get(i, 0)) for i in range(lo, end))


def visits(left, right, steps):
    """The tapes at each step to a new leftmost cell (from that cell on), and the number of steps until the halt."""
    rows = MACHINE.split('_')
    T = {(s, b): None if rows[s][3 * b] == '-' else (int(rows[s][3 * b]), 1 if rows[s][3 * b + 1] == 'R' else -1,
                                                    ord(rows[s][3 * b + 2]) - 65) for s in range(6) for b in (0, 1)}
    pad = 2000
    tape = [0] * pad + [int(c) for c in left + right]
    h, s, lo, out = pad + len(left), 3, pad, []
    for k in range(steps):
        e = T[s, tape[h]]
        if e is None:
            return out, k, h - pad, tape[lo:h + 1]
        tape[h] = e[0]; h += e[1]; s = e[2]
        if h < lo:
            lo = h; out.append((s, tape[lo:]))
    return out, None, h - pad, tape[lo:h + 1]


def halt_check():
    end = const('endWord')
    src = open(os.path.join(HERE, '..', 'lean', 'CycleHalt.lean')).read()
    n = list(map(int, re.findall(r'\d+', re.search(r'def haltWord : [^\n]*:= \[(.*)\]\n', src).group(1))))
    word = list(zip(n[::2], n[1::2]))
    l, r = cells([], 1, 1, word)
    a, k, h, tape = visits(l, r, 10**6)
    assert k == int(re.search(r'wrun (\d+)', src).group(1)) and h < len(l + r)
    c, k2, _, _ = visits(*cells([], 1, 6, end + [(0, 0)]), 381453)
    assert k2 is None
    same, first = 0, None
    for (s, x), (s2, y) in zip(reversed(a), reversed(c)):
        m = next((i for i, (p, q) in enumerate(zip(x, y)) if p != q), min(len(x), len(y)))
        if s != s2 or m < 200:
            break
        same += 1; first = first or m
    print(f'halt after {k} steps, {len(tape) - 1} cells from the left end; {len(a)} new leftmost cells, the last {same} as in the '
          f'cycle (at least 200 cells agree each time, {first} at the last)')


def main():
    if sys.argv[1:] == ['halt']:
        halt_check(); return
    if sys.argv[1:] == ['word']:
        l, r = cells([], 1, 6, const('endWord'))
        k, s, h, lo, tape = run(l, r, lambda k: k == 19)
        assert s == 'A' and h - lo == 5
        print(tape); return
    settled, end, out, other = map(const, ('settled', 'endWord', 'exitWord', 'otherWord'))
    if sys.argv[1:] == ['list']:
        print(*reversed(settled)); return
    steps = int(re.search(r'theorem cycle_window : wrun (\d+)', SRC).group(1))
    l, r = cells([], 1, 6, end + [(0, 0)])
    k, s, h, lo, tape = run(l, r, lambda k: k == steps)
    L, R = cells(settled, 0, 0, [])
    assert (s, tape) == ('D', L + R) and h - lo == len(L)
    print(f'cycle: {k} steps, left end moves {-lo} cells, {len(end)} frames ({len(l + r)} cells) -> list of {len(settled)}')
    # the stack machine from settled with exitWord
    S, t, r, fr, n = settled[:], 0, 0, out[:], 0
    raw = 0
    while True:
        if r == 0:
            j, r2 = fr.pop(0); S = [0] * j + [t + 1] + S; raw += 6 + 3 * j; t, r = 0, r2
        elif len(S) < 2:
            break
        else:
            m, x = S[:2]; S = S[2:]; fr.insert(0, (t, r - 1)); raw += 15 + 9 * m + 3 * t; t, r = x + 1, m
        n += 1
    assert (S, t, r, fr) == ([], 1, 6, other)
    l, r = cells([], 1, 6, end + [(0, 0)] + out)
    k, s, h, lo, tape = run(l, r, lambda k: k == steps + raw)
    L, R = cells([], 1, 6, other)
    assert (s, tape) == ('D', L + R) and h - lo == len(L)
    same = next(i for i, (a, b) in enumerate(zip(end, other)) if a != b)
    print(f'escape: {n} rules = {raw} steps later, {same} frames as before, then {other[same]} instead of {end[same]}')


if __name__ == '__main__':
    main()
