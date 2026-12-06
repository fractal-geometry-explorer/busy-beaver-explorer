"""What a merger does in 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---: start at a visit of C to the left end with an odd
block of length p (0, 1 or 2, a pair that is closing) between blocks x and y, run the machine to the next visit of C
and print the steps and the blocks then. Plain simulation of made-up starting tapes (not configurations of the
blank-tape run): it shows that the passes stop reaching the left end for hundreds of thousands of steps (a wall
forms at the merger) and that the blocks right of the merger come back rearranged.

usage: python3 merger_survey.py        (about 10 minutes)
"""
import re

TAB = {('A', 0): (1, 1, 'B'), ('A', 1): (0, 1, 'F'), ('B', 0): (1, -1, 'C'), ('B', 1): (0, 1, 'A'),
       ('C', 0): (0, -1, 'D'), ('C', 1): (0, -1, 'B'), ('D', 0): (1, 1, 'D'), ('D', 1): (1, -1, 'E'),
       ('E', 0): (0, 1, 'C'), ('E', 1): (0, 1, 'A'), ('F', 0): (1, 1, 'A')}


def expand(s):
    return [int(c) for c in re.sub(r'\((\d+)\)\^(\d+)', lambda x: x.group(1) * int(x.group(2)), s).replace(' ', '')]


def next_c(desc, maxn=3 * 10 ** 7):
    tape = [0] * 50 + expand(desc) + [0] * 400000
    pos, st, n, lo, far = 51, 'C', 0, 50, 51
    while n < maxn:
        b = tape[pos]
        if (st, b) not in TAB:
            return 'HALT', n
        w, d, q = TAB[(st, b)]
        tape[pos] = w
        op = pos
        pos += d
        st = q
        n += 1
        lo = min(lo, pos)
        far = max(far, pos)
        if pos <= lo + 1 and op > pos:
            if far - lo > 30 and st == 'C' and n > 10:
                s = ''.join(map(str, tape[lo:])).rstrip('0')
                return n, [len(x.group()) // 2 for x in re.finditer(r'(?:10)+', s)]
            far = pos
    return 'none', n


if __name__ == '__main__':
    print('p x y  steps to the next C visit  blocks then (from the start: 41 40 40 x p y 40 45 32)')
    for p in [0, 1, 2]:
        for x, y in [(40, 43), (41, 43), (40, 44), (60, 43), (40, 63), (50, 50)]:
            d = f'1 0 (10)^40 0 (10)^40 0 (10)^40 0 (10)^{x} 0 (10)^{p} 0 (10)^{y} 0 (10)^40 0 (10)^45 0 (10)^32 1'
            r = next_c(d)
            print(p, x, y, r[0], r[1] if isinstance(r[1], list) else '')
