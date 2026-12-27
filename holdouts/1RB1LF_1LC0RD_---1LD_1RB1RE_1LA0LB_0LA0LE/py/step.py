"""One visit moves a mark one number to the left: a check of the rule on made-up lists.

Numbers as in lists.py: [k0, m1, k1, ...], k single ones, then a run of m ones.  A 2 inside the list is the mark.
Between two visits to the left end (head in F on the 0 left of the list) the numbers around the mark change like this:

    g [m] h [2] k     ->     g-3 [2] m-1 [M] k+1       M = 2h+7 if h is 0 mod 3,  M = 2h+5 if h is 1 mod 3

With h = G - 3 (the mark took 3 from the gap G when it came) M is 2G+1 for G = 6a and 2G-1 for G = 6a+1: 12a+1 both times.
Compared are visits whose number behind k is unchanged (else the block at the right reached the mark in the same visit).

usage: python3 step.py FIRST_SEED LAST_SEED      (100 seeds: about a minute)
"""
import collections
import random
import sys

M = '1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE'
T = [None if M[i // 2 * 7 + i % 2 * 3 + 2] == '-' else
     (int(M[i // 2 * 7 + i % 2 * 3]), 1 if M[i // 2 * 7 + i % 2 * 3 + 1] == 'R' else -1, ord(M[i // 2 * 7 + i % 2 * 3 + 2]) - 65)
     for i in range(12)]


def numbers(t, i):
    """the list that starts at cell i, or None if two 0s stand side by side in it"""
    out, k = [], 0
    end = len(t) - 1
    while not t[end]:
        end -= 1
    while i <= end:
        r = i
        while t[r]:
            r += 1
        if r == i:
            return None
        if r - i == 1:
            k += 1
        else:
            out += [k, r - i]
            k = 0
        i = r + 1
    return out + [k]


def visits(x, steps):
    """the lists at the visits to the left end in state F"""
    t = [0] * 400
    for i, n in enumerate(x):
        t += [1] * n + [0] if i % 2 else [1, 0] * n
    t += [0] * 20000
    p = first = 399
    q = 0
    for _ in range(steps):
        a = T[2 * q + t[p]]
        if a is None:
            print('halt', x)
            return
        t[p] = a[0]
        p += a[1]
        q = a[2]
        if p < first:                   # a cell further left than ever before
            first = p
            if q == 5:
                yield numbers(t, p + 1)


def main():
    agree, other = collections.Counter(), []
    for seed in range(int(sys.argv[1]), int(sys.argv[2])):
        r = random.Random(seed)
        x = [r.choice([1, 3, 5, 7, 9])]
        for _ in range(r.randint(5, 7)):
            x += [6 * r.randint(1, 5) + 1, 6 * r.randint(1, 5) + r.randint(0, 1)]
        old = None
        for new in visits(x + [6 * r.randint(40, 60) + 2, 0], 1500000):
            if old and new:
                for i in range(5, len(old) - 4, 2):
                    if old[i] != 2 or 2 in old[3:i] or len(new) <= i + 2 or new[i + 2] != old[i + 2]:
                        continue
                    g, m, h, k = old[i - 3], old[i - 2], old[i - 1], old[i + 1]
                    want = [g - 3, 2, m - 1, 2 * h + (7 if h % 3 == 0 else 5), k + 1]
                    if h % 3 < 2 and new[i - 3:i + 2] == want and new[1:i - 3] == old[1:i - 3]:
                        agree[g % 6, m % 6, h % 6, k % 6] += 1
                    else:
                        other.append((old, new))
            old = new
    print('%d visits agree with the rule, %d do not' % (sum(agree.values()), len(other)))
    for key in sorted(agree):
        print('  g, m, h, k mod 6 = %d %d %d %d: %d' % (key + (agree[key],)))
    for old, new in other[:5]:
        print('  differs:', old, '->', new)


if __name__ == '__main__':
    main()
