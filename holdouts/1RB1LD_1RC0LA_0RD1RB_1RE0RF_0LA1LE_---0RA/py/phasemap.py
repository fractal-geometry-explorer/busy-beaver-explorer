"""Levels at each phase change of 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA, from the log of py/blockrun.py.

usage: python3 holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/phasemap.py [data/phases.jsonl]

Each log line holds the tape left of the head when it reaches the right end. The tape is turned into blocks 1^a 0^b
(run-length coded), split into level j = runs of at least 2 blocks 1^(6j+1) 00 (level 0 is the reservoir of 1 00),
and the script prints, per phase change, the count of every level with the short blocks before it, then checks the
halving map c'_(j+1) = floor(c_j / 2) - e with e in {0, 1} on levels j >= 1 (observed, not proved).
"""
import collections
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def to_blocks(tape):
    out = []
    ones = zeros = 0

    def close():
        nonlocal ones, zeros
        if ones or zeros:
            if out and out[-1][0] == ones and out[-1][1] == zeros:
                out[-1][2] += 1
            else:
                out.append([ones, zeros, 1])
        ones = zeros = 0

    def bit(b):
        nonlocal ones, zeros
        if b == '1':
            if zeros:
                close()
            ones += 1
        else:
            zeros += 1
    for tok in tape:
        m = re.fullmatch(r'C(\d+)\^(\d+)', tok)
        if not m:
            for b in tok:
                bit(b)
            continue
        k, n = 6 * int(m.group(1)) + 1, int(m.group(2))
        for b in '00' + '1' * k:
            bit(b)
        if n > 1:
            zeros = 2
            close()
            if n > 2:
                if out[-1][0] == k and out[-1][1] == 2:
                    out[-1][2] += n - 2
                else:
                    out.append([k, 2, n - 2])
            ones, zeros = k, 0
    close()
    return out


def levels(blocks):
    lv, junk = [], []
    for o, z, c in blocks:
        if o % 6 == 1 and c >= 2 and z == 2:
            lv.append(((o - 1) // 6, c, tuple(junk)))
            junk = []
        else:
            junk.extend([o if z == 2 else f'{o}/{z}'] * c)
    return lv, junk


def main(argv):
    path = argv[0] if argv else os.path.join(HERE, '..', 'data', 'phases.jsonl')
    rows = []
    for line in open(path):
        d = json.loads(line)
        lv, tail = levels(to_blocks(d['tape']))
        first = {}
        for j, c, jk in lv:
            first.setdefault(j, c)
        rows.append((d['t'], first))
        print(f"{d['t']:>18,}  " + '  '.join(f"[{' '.join(map(str, jk))}] {j}:{c}" for j, c, jk in lv))
    off = collections.Counter()
    pairs = 0
    for (t0, a), (t1, b) in zip(rows, rows[1:]):
        if t0 < 3e6:
            continue
        pairs += 1
        for j in a:
            if j >= 1 and a[j] >= 2 and j + 1 in b:
                off[a[j] // 2 - b[j + 1]] += 1
    print(f"\n{pairs} pairs of phase changes; floor(c_j/2) - c'_(j+1) on levels j >= 1:", dict(sorted(off.items())))


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
