"""The runs of this table as lists of numbers: every visit to the left end, by the accelerated simulator
bbtools.rleaccel_rec (blocks of 6, two carried), and the remainders mod 6 of the numbers.

A tape there is a row of runs of ones set apart by single 0s, written [k0, m1, k1, m2, k2, ...]: k single ones, then a
run of m ones, and so on.  The largest m is the big block; the list is what lies to its left.

usage: python3 lists.py A|E SECONDS [show N]     A: 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE
                                                 E: 1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA (mirrored)
"""
import collections
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py', 'bbtools'))
import rleaccel_rec  # noqa: E402

M = '1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE'
K = 6


def start_in(table, s):
    """the table with state s and state A swapped"""
    rows, p = table.split('_'), list(range(6))
    p[0], p[s] = s, 0

    def f(x):
        return x if x == '---' else x[:2] + chr(65 + p[ord(x[2]) - 65])
    return '_'.join(f(rows[p[i]][:3]) + f(rows[p[i]][3:]) for i in range(6))


def numbers(blocks):
    """[k0, m1, k1, ...] of run-length coded blocks, or None if the tape is not such a row"""
    out, ones, zeros, begun = [0], 0, 0, False
    for b, c in blocks:
        w = format(b, '0%db' % K)
        for part in ([w] * c if c <= 3 else [w, None, w]):
            if part is None:                    # the c - 2 copies in the middle
                if w == '1' * K:
                    ones += K * (c - 2)
                elif w == '101010' or w == '010101' and ones == 1:
                    out[-1] += K // 2 * (c - 2)
                else:
                    return None
                continue
            for ch in part:
                if ch == '1':
                    if zeros > 1 and begun:
                        return None
                    ones, zeros, begun = ones + 1, 0, True
                else:
                    if ones == 1:
                        out[-1] += 1
                    elif ones:
                        out += [ones, 0]
                    ones, zeros = 0, zeros + 1
    if ones == 1:
        out[-1] += 1
    elif ones:
        out += [ones, 0]
    return out


def visits(start, seconds):
    s = rleaccel_rec.RecSim(start_in(M, ord(start) - 65), K, back=2)
    t0, before = time.time(), False
    while time.time() - t0 < seconds and s.halted is None and s.nonhalt is None and s.overflow is None:
        s.run(s.nmacro + 1)
        left, right = s.stacks()
        now = s.d == -1 and len(left) == 1
        if now and not before:
            yield s.steps, numbers([(b, 1) for b in s.mm.backs(s.q)] + [(b, c) for b, c in reversed(right[1:])])
        before = now
    print('end of run:', 'HALT' if s.halted else s.nonhalt or s.overflow or 'time', 'at step 10^%d' % (len(str(s.steps)) - 1))


def main():
    sys.set_int_max_str_digits(0)
    start, seconds = sys.argv[1], float(sys.argv[2])
    show = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    n = lists = 0
    total, other = collections.Counter(), collections.Counter()
    for step, x in visits(start, seconds):
        n += 1
        if n <= show:
            print(step, x)
        if not x or len(x) < 3:
            continue
        big = max(range(1, len(x), 2), key=lambda i: x[i])
        left = x[:big]
        if x[big] < max(x) or 2 in left[6:]:     # the block is being recoded, or a change is on its way through the list
            continue
        lists += 1
        for i in range(8, len(left)):            # behind the first numbers, which the visit itself is changing
            place = len(left) - 1 - i
            total[place] += 1
            other[place] += left[i] % 6 != 1 if i % 2 else left[i] % 6 > 1
    print('%d visits to the left end, %d settled lists' % (n, lists))
    print('numbers with another remainder, by place from the big block (even: gaps, not 0 or 1 mod 6; odd: runs, not 1)')
    for p in sorted(total):
        print('  place %2d: %6d of %6d' % (p, other[p], total[p]))


if __name__ == '__main__':
    main()
