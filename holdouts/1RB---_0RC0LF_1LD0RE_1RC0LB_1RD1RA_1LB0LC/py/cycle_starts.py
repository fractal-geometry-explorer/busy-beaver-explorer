#!/usr/bin/env python3
"""List the block sizes and the counter at the start of each cycle of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC.

usage: cycle_starts.py STEPS

Runs the machine STEPS steps from blank tape, cell by cell.  A cycle starts when the tape is
`... 1 1 1 B> 0 1 (001)^N` with nothing after the counter.  For each such moment it prints the step, N, and the
sizes k of the blocks `1110 (110)^k` on the left, from the head outwards, as far as the left side has that form
(the number after `+` counts the cells beyond).  Then it compares each cycle with the next: the two nearest blocks
A, B are dropped, every other block is expected to have grown by 2, and the new counter to be A + 4B + 13; it
prints how many blocks agree and what stands at the far end before and after.
"""
import re
import sys

T = {'A': [(1, 1, 'B'), None], 'B': [(0, 1, 'C'), (0, -1, 'F')], 'C': [(1, -1, 'D'), (0, 1, 'E')],
     'D': [(1, 1, 'C'), (0, -1, 'B')], 'E': [(1, 1, 'D'), (1, 1, 'A')], 'F': [(1, -1, 'B'), (0, -1, 'C')]}


def blocks(left):
    """left: cells from the far end to the cell next to the `1 1 1`; block sizes from the head outwards."""
    t = ''.join(map(str, left))
    out = []
    while t:
        m = re.search(r'1110((?:110)*)$', t)
        if not m:
            break
        out.append(len(m.group(1)) // 3)
        t = t[:m.start()]
    return out, len(t.lstrip('0'))


def main():
    n = int(sys.argv[1])
    size = 400000
    tape = bytearray(size)
    pos = size // 2
    st = 'A'
    lo = hi = pos
    rows = []
    for step in range(n):
        b = tape[pos]
        if st == 'B' and b == 0 and tape[pos + 1] == 1 and tape[pos - 1] == 1 and tape[pos - 2] == 1 \
                and tape[pos - 3] == 1 and (hi - pos - 1) % 3 == 0 and hi > pos + 1 \
                and tape[pos + 2:hi + 1] == bytes([0, 0, 1]) * ((hi - pos - 1) // 3):
            bl, rest = blocks(tape[lo:pos - 3])
            rows.append((step, (hi - pos - 1) // 3, bl, rest))
        tr = T[st][b]
        if tr is None:
            print('HALT at step', step)
            break
        tape[pos] = tr[0]
        pos += tr[1]
        st = tr[2]
        if pos < lo:
            lo = pos
        if pos > hi:
            hi = pos
    for step, cnt, bl, rest in rows:
        print('step', step, ' N', cnt, ' blocks', ' '.join(map(str, bl)), '+', rest)
    ok = tot = 0
    for (s1, n1, b1, r1), (s2, n2, b2, r2) in zip(rows, rows[1:]):
        if len(b1) < 2:
            continue
        kept = [x + 2 for x in b1[2:]]
        c = 0
        while c < len(kept) and c < len(b2) and kept[c] == b2[c]:
            c += 1
        good = n2 == b1[0] + 4 * b1[1] + 13
        ok += good
        tot += 1
        print('cycle at', s1, ' A', b1[0], 'B', b1[1], ' N\'', n2, 'as predicted' if good else 'NOT A + 4B + 13',
              ' blocks agreeing', c, 'of', len(kept), ' far end', b1[2 + c:], '+', r1, '->', b2[c:], '+', r2)
    print('cycle starts', len(rows), ' counter as predicted in', ok, 'of', tot, 'cycles compared')


if __name__ == '__main__':
    main()
