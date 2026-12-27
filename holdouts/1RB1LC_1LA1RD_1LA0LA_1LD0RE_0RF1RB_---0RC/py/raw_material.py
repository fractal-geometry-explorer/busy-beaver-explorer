"""What the left counter leaves on the tape, and whether the counter's value matters for a halt.

`rule N`     The tape is `0 V` at the cut of new_cut.py. The left end holds a string of digits, no two 0s in a row, first
             and last digit 1. Cut the string between adjacent 1s; a piece with z zeros becomes a run of 4z + 1 in the
             next V (the last piece joins what is right of it). Checked for every string of up to N digits (20).
`classes`    Streams (blocks.py) over arbitrary odd runs 1..43. X = every stream made of D and F with infinitely many D,
             periodic or not. A run of 1 sends D on as FD and F as D, so it keeps X; a run of 3 or more does nothing on F
             in any cell state it can reach, so to it every X is D D D .. . The classes B.., BE.., X stay among
             themselves with one exception, BE.. into a run of 1.
`halts [N]`  From the machine's own V4 = 1 3 3 3 9 5 6, with every string of up to N digits (18) in the left end: which
             ones halt within the next epoch, and the same tape run by plain simulation.
"""
import itertools
import sys
import blocks as S
import new_cut as N
import rebuild as R


def strings(n):
    for d in itertools.product((0, 1), repeat=n):
        if d[0] and d[-1] and not any(a == b == 0 for a, b in zip(d, d[1:])):
            yield d


def pieces(d):
    out = [0]
    for a, b in zip(d, d[1:]):
        if a and b:
            out.append(0)
        out[-1] += b == 0
    return [4 * z + 1 for z in out]


def right_side(v):
    vis, cells, top, _ = R.situation(v, ('', 'B'))
    return None if cells is None else (list(cells), list(top))


def next_v(right, d):
    return N.come_back(([c for x in d for c in (x, x)] + [0, 1] + right[0], right[1]))


def v4():
    w = [8]
    for _ in range(3):
        w = R.epoch(w)[1]
    return N.v_from_w(w)


def cmd_rule(n=20):
    right, tot = right_side(v4()), 0
    for k in range(1, n + 1):
        for d in strings(k):
            p, v = pieces(d), next_v(right, d)
            assert v[:len(p) - 1] == p[:-1], (d, v)
            tot += 1
    print('all %d strings of up to %d digits follow the rule' % (tot, n))


def is_x(s):
    return set(s[0] + s[1]) <= {'D', 'F'} and 'D' in s[1]


def cmd_classes(maxrun=43):
    one = [1, 0]
    assert S.through(('', 'D'), one) == ('', 'FD')
    for x, sent in (('D', 'FD'), ('F', 'D')):
        c, ex, st = S.run_block(one, 'L', ord(x) - 65)
        o = ''
        while ex == 'R':
            o += chr(65 + st)
            c, ex, st = S.run_block(c, 'R', S.C)
        assert (list(c), ex, st, o) == (one, 'L', S.C, sent)
    for r in range(3, maxrun + 1, 2):
        start = tuple([1] * r + [0])
        seen, todo = {start}, [start]
        while todo:
            b = todo.pop()
            assert S.run_block(b, 'L', S.F) == (b, 'L', S.C)
            c, ex, st = S.run_block(b, 'L', S.D)
            while ex == 'R':
                c, ex, st = S.run_block(c, 'R', S.C)
            assert (ex, st) == ('L', S.C)
            if c not in seen:
                seen.add(c)
                todo.append(c)
    print('a run of 1 keeps X; odd runs 3..%d do nothing on F in every reachable cell state' % maxrun)
    name = lambda s: 'X' if is_x(s) else S.show(s)
    for s in (('', 'B'), ('B', 'E'), ('', 'D'), ('B', 'D')):
        print(name(s).ljust(5), ' '.join('%d:%s' % (r, name(S.through(s, [1] * r + [0]))) for r in range(1, 20, 2)))
    out = {(name(s), r) for s in (('', 'B'), ('B', 'E'), ('', 'D')) for r in range(1, maxrun + 1, 2)
           if name(S.through(s, [1] * r + [0])) not in ('(B)', 'B(E)', 'X')}
    assert out == {('B(E)', 1)}
    print('B.., BE.. and X stay among themselves for odd runs 1..%d, except BE.. into a run of 1' % maxrun)


def plain(v, limit=10 ** 6):
    """Steps until the machine halts from the tape `0 v`, head in A on the blank left of it."""
    cells = [0] + [c for r in v for c in [1] * r + [0]]
    t, p, s = {i: c for i, c in enumerate(cells)}, -1, S.A
    for k in range(limit):
        tr = S.TR[s, t.get(p, 0)]
        if tr is None:
            return k
        t[p], d, s = tr
        p += d


def cmd_halts(n=18):
    v = v4()
    print('V4 =', *v)
    right, tot = right_side(v), 0
    for k in range(1, n + 1):
        for d in strings(k):
            x = next_v(right, d)
            tot += 1
            if R.situation(x, ('', 'B'))[0] == 'HALT':
                print('string', ''.join(map(str, d)), '-> V =', *x, '-> plain simulation halts at step', plain(x))
    print('%d strings tried' % tot)


if __name__ == '__main__':
    {'rule': cmd_rule, 'classes': cmd_classes, 'halts': cmd_halts}[sys.argv[1]](*map(int, sys.argv[2:]))
