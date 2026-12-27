"""Compare c/graytail.cpp with the carry-by-carry tail model of tailhash.py.

After each of the listed numbers of phases both programs must have the same X and the same tail, cell for cell
(read as blocks (10)^D s); then the C++ run is repeated with another cut length for long blocks.

usage: python3 check_graytail.py [PHASES]   (default 30; needs g++ and GMP)
"""
import os
import subprocess
import sys
import tempfile

import tailhash as th

HERE = os.path.dirname(os.path.abspath(__file__))


def blocks(runs):
    """the blocks [D, s] of a tail given as runs, without the blank ones at the end"""
    out, D, half = [], 0, False        # half: a 1 has been read that may start a 10
    for w, n in runs:
        n = n[0]
        if w == (1, 0, 1, 0) and n:    # a long run of 10
            if half:
                out.append([D, 1])
                D = 0
            D, half = D + 2 * n, False
            continue
        if w == (0, 1, 0, 1) and n:    # the same, one cell later
            if half:
                D += 2 * n
            else:
                out.append([D, 0])
                D, half = 2 * n - 1, True
            continue
        for a in w * n:
            if half and a:
                out.append([D, 1])
                D = 0
            elif half:
                D, half = D + 1, False
            elif a:
                half = True
            else:
                out.append([D, 0])
                D = 0
    if half:                           # the last 1, then blank tape: one more 10
        D += 1
    out.append([D, 0])
    while out and out[-1] == [0, 0]:
        out.pop()
    return out


def main():
    phases = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    with tempfile.TemporaryDirectory() as tmp:
        exe, dump = os.path.join(tmp, 'graytail'), os.path.join(tmp, 'dump')
        subprocess.check_call(['g++', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'graytail.cpp'), '-lgmpxx', '-lgmp'])

        def run(which, n, *options):
            subprocess.check_call([exe, which, str(n), '-d', dump, *options], stdout=subprocess.DEVNULL)
            with open(dump) as f:
                return int(f.readline()), [[int(x) for x in line.split()] for line in f]

        for which in ('own', 'twin'):
            X, T = th.start(which)
            H = th.Hash()
            for k in range(1, phases + 1):
                X, T = th.phase(H, X, T)
                if k <= 5 or k % 5 == 0:
                    assert run(which, k) == (X, blocks(T)), (which, k)
            assert run(which, 1000) == run(which, 1000, '-k', '70'), which
            print('%s: same X and tail for %d phases; same with another cut length after 1000' % (which, phases))


if __name__ == '__main__':
    main()
