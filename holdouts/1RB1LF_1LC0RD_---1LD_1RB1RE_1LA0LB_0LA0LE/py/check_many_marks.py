"""Check lean/ManyMarks.lean against the plain machine: random rows, with left sides that send the head back in state B or E.

usage: python3 check_many_marks.py      (a few seconds)
"""
import random

from check_right_end import T, row


def run_from(left, right, q, pos_right=0, cap=10**6):
    """run until the head reads the first cell right of `right` (or blank there); returns (state, cells of left + right)"""
    t = [0] * 200 + [int(c) for c in left + right]
    p, n = 200 + len(left) + pos_right, 0
    while p < len(t):
        a = T[2 * q + t[p]]
        if a is None or n > cap:
            return None, ''
        t[p] = a[0]
        p += a[1]
        q = a[2]
        n += 1
    return 'ABCDEF'[q], ''.join(map(str, t)).lstrip('0')


def turn(s):
    """one turn: the state the head leaves in, and the row it leaves (without the `1` or `101` it carries)"""
    q, x = run_from(s, '1010', 0)
    return q, x[:-1] if q == 'B' else x[:-3]


def main():
    r = random.Random(5)
    ri = r.randint
    c = dict(merge=0, split0=0, split1=0, split2=0, two=0, block=0)
    for _ in range(6000):
        # a random row with a mark somewhere
        left = '10' * ri(1, 7) + row([(ri(1, 3), ri(1, 9)) for _ in range(ri(0, 2))])
        left += r.choice(['', '110' + '10' * ri(0, 5), '100' + '10' * ri(1, 5)]) + '100' * (2 * ri(0, 3))
        g, y = ri(0, 9), ri(0, 6)
        e1, l1 = turn(left)
        if e1 != 'B':
            continue
        e2, l2 = turn(l1)
        now = turn(left + '10' * (g + 4) + '110' + '10' * y)
        if e2 == 'B':
            assert now == ('E', l2 + '10' * (g + y + 3))
            c['merge'] += 1
        elif e2 == 'E' and l2.endswith('100100') and g >= 3 and y >= 2:
            a, s = g // 3 - 1, l2[:-6] + '100110'
            want = [('B', s + '100' * (2 * a + 4) + '10' * (y + 2)), ('E', s + '100' * (2 * a + 4) + '10' * (y + 2)),
                    ('B', s + '100' * (2 * a + 3) + '110' + '100100' + '10' * (y + 1))][g % 3]
            assert now == want
            c['split%d' % (g % 3)] += 1
    for _ in range(100):
        s, a, k = '10' * ri(1, 5) + row([(ri(0, 2), ri(0, 4))]), ri(0, 5), ri(0, 6)
        assert turn(s + '100100' + '10' * (3 * a + 3) + '100' + '10' * (k + 2)) == \
            ('B', s + '100110' + '100' * (2 * a + 1) + '110' + '100100' + '10' * (k + 2))
        c['two'] += 1
        for n, x, rest in [(3, '11010101011', '100' * (2 * a + 1) + '110' + '100100' + '10' * 4),
                           (5, '11010101011', '100' * (2 * a + 4) + '10' * 4 + '110' + '10' * 2),
                           (4, '1110101011', '100' * (2 * a + 4) + '10' * 2 + '110' + '10' * 2),
                           (5, '1110101011', '100' * (2 * a + 3) + '110' + '100100' + '10' * 2)]:
            if s[-1] != '0':
                continue
            t = [0] * 50 + [int(z) for z in s + '100100101' + '10' * (3 * a + n) + x] + [0] * 60
            p, q = 50 + len(s) + 9, 4
            want = s + '100110' + rest + '1'
            for _ in range(10**5):
                if q == 4 and ''.join(map(str, t)).strip('0') == want.strip('0') and p == 50 + len(want):
                    break
                b = T[2 * q + t[p]]
                t[p] = b[0]
                p += b[1]
                q = b[2]
            else:
                raise AssertionError((s, a, n, x))
            c['block'] += 1
    print('all agree:', c)


if __name__ == '__main__':
    main()
