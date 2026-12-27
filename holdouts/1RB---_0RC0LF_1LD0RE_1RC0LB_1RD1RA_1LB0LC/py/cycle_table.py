#!/usr/bin/env python3
"""The far end of the block list of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, cycle by cycle.

usage: cycle_table.py LISTING [all]

LISTING is the output of `lean --run lean/EngineRun.lean N A cycles` (or of a compiled copy): one line
`S k | left | right` for each start of a cycle, each side as runs `word*count` from the head outwards.

For each pair of consecutive cycle starts it drops the two nearest blocks A, B, checks the new counter against
A + 4B + 13, counts how many of the other blocks grew by exactly 2, and prints what stands beyond them before and
after: the remaining blocks (runs of equal sizes as `size^count`), and `r`, the number of cells of the left side
beyond the last block of the form `1110 (110)^k`.  `d` is (N - 1)/2 minus the number of blocks.  The table is
sorted by the far end before, then r, then d.  With `all` the cycles are printed in order instead.
"""
import re
import sys


def expand(side):
    return ''.join(w * int(n) for w, n in (tok.split('*') for tok in side.split()))


def blocks(left):
    """left: cells from the head outwards, starting with the `1 1 1`; sizes of the blocks and the cells beyond."""
    t = left[3:]
    out = []
    i = 0
    while True:
        m = re.match(r'((?:011)*)0111', t[i:])
        if not m:
            break
        out.append(len(m.group(1)) // 3)
        i += m.end()
    return out, t[i:].rstrip('0')


def comp(sizes):
    runs = []
    for x in sizes:
        if runs and runs[-1][0] == x:
            runs[-1][1] += 1
        else:
            runs.append([x, 1])
    return ' '.join(str(x) if k == 1 else '%d^%d' % (x, k) for x, k in runs) or '-'


def main():
    rows = []
    for line in open(sys.argv[1]):
        if not line.startswith('S ') or line.count(' | ') != 2:
            continue
        _, left, right = line.rstrip('\n').split(' | ')
        left, right = expand(left), expand(right)
        m = re.match(r'01((?:001)*)0*$', right)
        if not m or not left.startswith('111'):
            continue
        b, rest = blocks(left)
        rows.append((len(m.group(1)) // 3, b, rest))
    table = []
    ok = tot = 0
    for (n1, b1, r1), (n2, b2, r2) in zip(rows, rows[1:]):
        if len(b1) < 2:
            continue
        kept = [x + 2 for x in b1[2:]]
        c = 0
        while c < len(kept) and c < len(b2) and kept[c] == b2[c]:
            c += 1
        tot += 1
        ok += n2 == b1[0] + 4 * b1[1] + 13
        table.append((comp(b1[2 + c:]), len(r1), (n1 - 1) // 2 - len(b1), comp(b2[c:]), len(r2), n1, len(b1)))
    if len(sys.argv) <= 2:
        table.sort(key=lambda t: (t[0], t[1], t[2]))
    print('%-22s %5s %5s    %-40s %5s   %6s %6s' % ('far end before', 'r', 'd', 'far end after', 'r', 'N', 'blocks'))
    for t in table:
        print('%-22s %5d %5d -> %-40s %5d   %6d %6d' % t)
    print('cycle starts', len(rows), ' counter A + 4B + 13 in', ok, 'of', tot, 'cycles compared')


if __name__ == '__main__':
    main()
