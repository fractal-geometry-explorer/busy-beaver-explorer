"""A second place to cut an epoch: the head, coming back after a rebuild, stands in state A on the blank cell left of
everything written, and the tape is `0 V`.

Checks, each against a plain simulation:
1. the left end alone (blank half-line, entered from the right in C) sends the head on in B every time, and after its
   n-th sending it holds the n-th string with no two 0s in a row that starts and ends in 1, cells doubled, then 0 1;
2. the epoch map on V (every block under the stream B B B ..) gives the next V;
3. the first V are on the simulated tape.
Usage: python3 new_cut.py [sendings, default 3000]
"""
import collections
import sys
import rebuild as R

TNF = '1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC'
A, B, C = 0, 1, 2
TR = {(s, b): (int(r[3 * b]), 1 if r[3 * b + 1] == 'R' else -1, ord(r[3 * b + 2]) - 65)
      for s, r in enumerate(TNF.split('_')) for b in (0, 1) if r[3 * b] != '-'}


def runs(cells):
    while cells[-1] == 0:
        cells.pop()
    return [len(x) for x in ''.join(map(str, cells)).split('0')]


def left_end(n):
    """States in which the half-line sends the head on, and its cells after each of the first n sendings."""
    t, sent, cells, p, s = collections.defaultdict(int), [], [None], -1, A
    while len(sent) < n:
        t[p], d, s = TR[s, t[p]]
        p += d
        if p > 0:
            sent.append(s)
            cells.append([t[k] for k in range(min(k for k in t if t[k]), 1)])
            p, s = 0, C
    return sent, cells


def come_back(cells):
    """The head enters the cells from the right end of the waiting part in A and leaves on the left."""
    t, p, s = cells[0] + cells[1] + [0] * 8, len(cells[0]) - 1, A
    while p >= 0:
        t[p], d, s = TR[s, t[p]]
        p += d
    assert s == A and t[0] == 0
    return runs(t[1:])


def v_from_w(w):
    """V of the epoch that starts from the tape `0 1 0 W`."""
    _, cells, top, m = R.situation(w, ('', 'D'))
    return come_back(([d for d in R.fib_string(m) + [1] for _ in (0, 1)] + list(cells), list(top)))


def simulate(steps):
    """Every V the machine itself shows in its first `steps` steps."""
    t, p, s, lo, out = collections.defaultdict(int), 0, A, 0, []
    for _ in range(steps):
        t[p], d, s = TR[s, t[p]]
        p += d
        if p < lo:
            lo = p
            if s == A and t[p + 1] == 0:
                out.append(runs([t[k] for k in range(p + 2, max(t) + 1)] + [0]))
    return out


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    sent, cells = left_end(N)
    fib, m = [None], 0
    while len(fib) <= N:
        m += 1
        f = R.fib_string(m)
        if f[-1] == 1:
            fib.append([d for d in f for _ in (0, 1)] + [0, 1])
    assert set(sent) == {B} and cells == fib
    print('left end: %d sendings, all in B, and all %d strings as described' % (N, N))
    w, v = [8], []
    for _ in range(9):
        v.append(v_from_w(w))
        w = R.epoch(w)[1]
    for k in range(len(v) - 1):
        _, c, top, m = R.situation(v[k], ('', 'B'))
        if m > N:
            print('V%d needs %d sendings; stopped' % (k + 1, m))
            break
        assert come_back((cells[m] + list(c), list(top))) == v[k + 1]
        print('V%d -> V%d exact (%d sendings, %d runs)' % (k + 1, k + 2, m, len(v[k + 1])))
    s = simulate(2000000)
    n = len(s) - s.index(v[0])
    assert s[-n:] == v[:n]
    print('the first %d V are those of the machine\'s own tape' % n)
