"""Check lean/RightEnd.lean, lean/RoundEnd.lean and lean/NewBlock.lean against the plain machine: random rows, blank tape around, and the
configuration each theorem names must occur in the run (same cells, state and head position).

usage: python3 check_right_end.py      (under a second)
"""
import random

M = "1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE"
T = [None if M[7 * q + 3 * a + 2] == '-' else
     (int(M[7 * q + 3 * a]), 1 if M[7 * q + 3 * a + 1] == 'R' else -1, ord(M[7 * q + 3 * a + 2]) - 65)
     for q in range(6) for a in (0, 1)]


def row(z):
    return ''.join('100' * (2 * r) + '10' * g for r, g in reversed(z))


def reaches(s, p, s2, p2, cap=3 * 10**6, out_e=False):
    """steps from `s A> 1010 p` (out_e: from `s 101 E> p`) to `s2 A> 1010 p2`, blank around both; None if it does not happen within cap steps"""
    off = 300
    t = [0] * off + [int(c) for c in s + ('101' if out_e else '1010') + p] + [0] * 2000
    pos, q = (off + len(s) + 3, 4) if out_e else (off + len(s), 0)
    want = [int(c) for c in s2 + '1010' + p2]
    for n in range(1, cap):
        a = T[2 * q + t[pos]]
        if a is None:
            return None
        t[pos] = a[0]
        pos += a[1]
        q = a[2]
        if q == 0 and t[pos:pos + 4] == [1, 0, 1, 0]:
            o = pos - len(s2)
            if o > 0 and t[o:o + len(want)] == want and not any(t[:o]) and not any(t[o + len(want):]):
                return n
    return None


def block_a(m):
    return '1' * (6 * m + 11) + '011'


def block_b(m):
    return '1' * (6 * m + 14)


def gap(y):
    return '10' * (y + 1) + '11'


def main():
    r = random.Random(3)
    ri = r.randint
    count = [0, 0, 0, 0, 0]
    for _ in range(60):
        w = [(ri(0, 2), ri(0, 4)) for _ in range(ri(0, 2))]
        z = [(ri(0, 2), ri(0, 4)) for _ in range(ri(0, 2))]
        k0, g, b, h, k, m = ri(0, 4), ri(0, 6), ri(0, 2), ri(0, 9), ri(0, 5), ri(0, 5)
        if h % 3:
            s = ('10' * (k0 + 1) + row(w) + '10' * (g + 3) + '100' * (2 * b + 2) + '10' * h + '100' + '10' * (k + 1) + row(z))
            e = ('10' * (k0 + 3) + row(w) + '10' * g + '100' + '10' * (6 * b + 7) + '100' * (2 * (h // 3) + 2)
                 + '10' * (k + 2) + row(z))
            assert reaches(s, block_a(m), e, block_b(m))
            count[0] += 1
            if h % 3 == 1:
                assert reaches(s, block_b(m), e, block_a(m))
                assert reaches(s, gap(m + 2 * b + 3), e, gap(m))
                count[1] += 1
                count[2] += 1
        w = [(ri(0, 2), ri(0, 4)) for _ in range(ri(0, 3))]
        assert reaches('10' * (k0 + 1) + row(w) + '10' * (g + 3), block_b(m),
                       '10' * (k0 + 5) + row(w) + '10' * g + '100' + '10', gap(4 * m + 9))
        count[3] += 1
        s, a, x = '10' * (k0 + 1) + row(w), ri(0, 6), ri(0, 4)
        assert reaches(s + '100' * (x + 5), '10' * (3 * a + 4) + '11010101011',
                       s + '100' * (x + 1) + '110' + '10' * 9, block_b(a), out_e=True)
        assert reaches(s + '100' * (x + 2), '10' * (3 * a + 3) + '1110101011',
                       s + '100' * x + '110' + '10' * 3, block_b(a), out_e=True)
        count[4] += 2
    print('all agree: number_with_block %d, number_with_block\' %d, number_with_gap %d, round_end_row %d, new block %d' % tuple(count))


if __name__ == '__main__':
    main()
