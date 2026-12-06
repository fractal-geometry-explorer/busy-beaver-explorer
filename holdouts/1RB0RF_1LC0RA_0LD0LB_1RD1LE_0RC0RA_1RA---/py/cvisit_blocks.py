"""Check the separator drift rule on the C-phase visits to the left end of 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---.

Input: the output of c/cvisits.c (one line per arrival of the head at the left end in state C after an excursion of
more than 30 cells: step, offset, tape from the left end).  Each tape is read as blocks (10)^a separated by single 0s.
Between two consecutive visits the rule predicts a_1 - 1, then +2, -2, +2, ... for every block: separator i moves one
block left if i is odd and one block right if i is even.  The script reports, for each pair of consecutive visits, how
many blocks from the left end follow the rule before the first exception, and what happened at the left end.

usage: python3 cvisit_blocks.py cvisits.txt
"""
import sys


def blocks(s):
    s = s.rstrip('0')
    b, i = [], 0
    while i < len(s):
        k = 0
        while s.startswith('10', i):
            i += 2
            k += 1
        b.append(k)
        if i < len(s):
            if s[i] == '0':
                i += 1
            else:
                return b, s[i:i + 20]
    return b, None


def main(path):
    rows = []
    for line in open(path):
        n, _, s = line.split()
        b, bad = blocks(s)
        rows.append((int(n), b, bad))
    for (n0, b0, _), (n1, b1, bad1) in zip(rows, rows[1:]):
        pred = [a + (-1 if i == 0 else (2 if i % 2 else -2)) for i, a in enumerate(b0)]
        k = 0
        while k < min(len(pred), len(b1)) and pred[k] == b1[k]:
            k += 1
        note = ''
        if k == 0:
            note = f'left end: {b0[:3]} -> {b1[:3]}'
        print(f'{n0:>13} -> {n1:>13}  blocks {len(b0):>3} -> {len(b1):>3}  rule holds for the first {k} blocks  {note}'
              + (f'  (non-block tail {bad1!r})' if bad1 else ''))


if __name__ == '__main__':
    main(sys.argv[1])
