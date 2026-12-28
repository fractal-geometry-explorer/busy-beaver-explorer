#!/usr/bin/env python3
"""Does the round of table T45 follow the round of table T20 (busycoq's SOC5255Group.v machines)? README.md, 28 December 2026.

The two tables share the rows 1RB0RE_1LC1RA_1LD0LC and the entries D1, E0, F0; they differ only in D0 and E1. So a stretch of the run
that uses neither entry is the same on both. This script follows both from blank tape to the first 40 moments the head is in A on the
first blank cell right of everything written, counts per stretch how often D0 and E1 fire, and runs the T20 table from each tape of the
T45 run to compare the next such tape.

usage: socport.py [VISITS]"""
import sys, collections
T45 = "1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---"
T20 = "1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---"


def table(t):
    d = {}
    for i, r in enumerate(t.split('_')):
        for b in (0, 1):
            x = r[3 * b:3 * b + 3]; d['ABCDEF'[i], b] = None if x[0] == '-' else (int(x[0]), x[1], x[2])
    return d


def right(tape): return max([p for p, v in tape.items() if v] or [0])


def run(M, tape, pos, st, use=None, limit=10 ** 7):
    """to the next moment in A on the first blank cell right of everything; returns (end, tape, pos, state)"""
    tape = dict(tape)
    for _ in range(limit):
        b = tape.get(pos, 0); tr = M[st, b]
        if tr is None: return 'halt', tape, pos, st
        if use is not None: use[st, b] += 1
        tape[pos], d, st = tr; pos += 1 if d == 'R' else -1
        if st == 'A' and pos > right(tape): return 'visit', tape, pos, st
    return 'limit', tape, pos, st


def word(tape):
    lo = min([p for p, v in tape.items() if v]); return ''.join(str(tape.get(i, 0)) for i in range(lo, right(tape) + 1))


def main(n):
    out = {}
    for name, t in (('T45', T45), ('T20', T20)):
        M = table(t); c = ({}, 0, 'A'); visits, row = [], []
        for _ in range(n):
            u = collections.Counter(); e, *c = run(M, *c, use=u)
            assert e == 'visit', e
            visits.append(tuple(c)); row.append(f"{u['D', 0]}/{u['E', 1]}")
        out[name] = visits
        print(f'{name} {t}: D0/E1 per stretch:', ' '.join(row))
    M20, M45 = table(T20), table(T45); same = other = halt = 0
    for c in out['T45'][:-1]:
        a = run(M45, *c); b = run(M20, *c)
        if b[0] == 'halt': halt += 1
        elif word(a[1]) == word(b[1]): same += 1
        else: other += 1
    print(f'T20 table run from the {n - 1} tapes of the T45 run: same next tape {same}, another tape {other}, halts {halt}')


if __name__ == '__main__': main(int(sys.argv[1]) if len(sys.argv) > 1 else 40)
