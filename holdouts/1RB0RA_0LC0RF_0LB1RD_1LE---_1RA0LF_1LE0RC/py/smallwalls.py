"""What ends a counter: made-up short walls (24 December 2026).

Everything here is in the frame of the mirror machine 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE, where the wall of
the present counter was decoded (its README, "The digit carry rule"):

    C>0 (01101)^n  H  D_0 ... D_45  E  (10001101)^30        H 44 cells, D_j 25 cells, E 139 cells

1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC is that run in a mirror with one more word at the far end (proved), so
what is seen here is seen there.

The real counter has 46 digits and its carries reach E only near 10^38 steps.  This script keeps H, E and the tail
from the real wall at the first sweep after step 2*10^7 and puts only K of its digits between them (K = 0..3), with
a block of 3 words, and runs the machine itself.  Now the carries reach E within a few sweeps.  The walls are made
up: nothing says the run ever has such a wall.  They show what kinds of thing the far end can do.

It prints, for each K, the sweeps (visits of the head in state C to the left end with the tape 0 (01101)^n W) at
which the length of W, the number of tail words or the first 44 cells of W change, and the tape at the end.

With "hunt" it looks for a halt instead: N made-up walls (0 to 4 digits taken from one of the 26 real walls between
steps 2*10^7 and 2.1*10^7, 1 to 30 tail words, a block of 0 to 6 words; random, seed 1), each run for 2*10^8 steps.
400 walls: no halt (24 December 2026).

usage: python3 smallwalls.py [STEPS]      (default 3e9, about 3 minutes; K = 3 needs 4e10 to finish its rebuild)
       python3 smallwalls.py hunt [N]     (default 400, about 15 minutes)
"""
import os
import random
import re
import subprocess
import sys
import tempfile

SISTER = '1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE'
HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(tempfile.gettempdir(), 'records_114265')
ABBR = (('01101', 'b'), ('10100', 'c'), ('10001101', 't'), ('0101100110111001100110111', 'f'))


def short(s):
    for w, name in ABBR:
        s = re.sub('(?:%s){3,}' % w, lambda m: ' %s^%d ' % (name, len(m.group()) // len(w)), s)
    return s


def records(steps, *start):
    if not os.path.exists(EXE):
        subprocess.run(['gcc', '-O2', '-o', EXE, os.path.join(HERE, '../c/records.c')], check=True)
    out = subprocess.run([EXE, SISTER, str(steps), *start], capture_output=True, text=True, check=True).stdout
    return [l.split() for l in out.splitlines()]


def sweeps(recs):
    """(step, n, W) at each left-end record in state C whose tape is 0 (01101)^n W with W not starting 01101."""
    for r in recs:
        if r[0] == 'L' and r[2] == 'C' and not r[3].startswith('000'):
            m = re.match(r'0(?:01101)*', r[3])
            yield int(r[1]), (m.end() - 1) // 5, r[3][m.end():]


def real_wall():
    *_, (s, n, w) = sweeps(records('2.1e7'))
    assert len(w) == 1573
    return w


def main(steps):
    w = real_wall()
    H, E, tail = w[:44], w[1194:1333], w[1333:]
    assert tail == '10001101' * 30
    for K in range(4):
        tape = '0' + '01101' * 3 + H + w[44:44 + 25 * K] + E + tail
        recs = records(steps, tape, '0', 'C')
        print(f'K = {K} digits, {steps} steps')
        prev, cnt = None, 0
        for s, n, x in sweeps(recs):
            cnt += 1
            nt = len(re.search(r'(?:10001101)*$', x).group()) // 8
            key = (len(x) - 8 * nt, nt, x[:44] == H)
            if key != prev:
                print(f'  sweep {cnt} (step {s}, block of {n} words): wall of {key[0]} cells + {nt} tail words, '
                      f'first 44 cells {"= H" if key[2] else short(x[:44])}')
                prev = key
        last = recs[-1]
        print(f'  {cnt} sweeps; ' + ('HALT at step ' + last[1] if last[0] == 'HALT'
                                     else f'at step {last[1]}: {short(last[4])[:160]}'))
    return 0


def hunt(trials):
    ws = [w for s, n, w in sweeps(records('2.1e7')) if s > 2e7]
    H, E = ws[-1][:44], ws[-1][1194:1333]
    rng, halts = random.Random(1), 0
    for i in range(trials):
        K, w, nt, n, off = rng.randint(0, 4), rng.choice(ws), rng.randint(1, 30), rng.randint(0, 6), rng.randint(0, 3)
        tape = '0' + '01101' * n + H + w[44 + 25 * off:44 + 25 * (off + K)] + E + '10001101' * nt
        last = records('2e8', tape, '0', 'C')[-1]
        if last[0] == 'HALT':
            halts += 1
            print(f'HALT at step {last[1]}: K = {K}, digits from {off}, {nt} tail words, block of {n} words')
    print(f'{trials} made-up walls, 2e8 steps each: {halts} halts')
    return 0


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'hunt':
        sys.exit(hunt(int(sys.argv[2]) if len(sys.argv) > 2 else 400))
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else '3e9'))
