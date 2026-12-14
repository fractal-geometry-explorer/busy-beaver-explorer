"""After each overflow: the top run comes back as digits 0 of the same length (README "The overflow resets the top
run"; computed). For each tape of py/preov.py, run the machine until the head has been past the left end and is back
at its start cell, then read the top run again (py/toprun.py) and check: the same length up to the word at each end of the run (at least k - 2), and its word is a digit 0
(0100 = d1 zero, 0001 = d2 zero, 0010 = broken d0 zero; a run of 4-cell words is read at every offset, so these show
up as rotations). usage: python3 py/toprun_after.py preov_5.4e279.txt"""
import sys
from toprun import toprun

T = {('A', 0): (1, 1, 'B'), ('A', 1): (0, -1, 'D'), ('B', 0): (0, -1, 'C'), ('B', 1): (0, 1, 'E'),
     ('C', 0): (1, -1, 'A'), ('C', 1): (0, 1, 'D'), ('D', 0): (0, 1, 'B'), ('D', 1): (0, -1, 'D'),
     ('E', 0): (1, 1, 'C'), ('E', 1): (1, 1, 'F'), ('F', 0): (1, 1, 'A'), ('F', 1): None}
ZERO = {'0100', '1000', '0001', '0010'}   # rotations of one 1 in four cells


def main(path):
    lines = open(path).read().split('\n')
    lines = [l for l in lines if l.startswith('T ')][:-1]   # the last tape is after the job's last overflow
    ok = 0
    worst = 10 ** 9
    for i, line in enumerate(lines):
        f = line.split()
        lo, p, s, cells = int(f[2]), int(f[3]), f[4], f[6]
        tape = [int(c) for c in cells]
        pad = 64
        tape = [0] * pad + tape + [0] * 200000
        base = lo - pad
        k0, _, w0 = toprun(cells)
        q = p - base; start = q; left = None; t = 0
        while t < 5000000:
            c = tape[q]
            tr = T[(s, c)]
            if tr is None:
                print(i, 'HALT'); break
            tape[q] = tr[0]; q += tr[1]; s = tr[2]; t += 1
            if q < pad and left is None:
                left = t
            if left is not None and q == start:
                break
        first = next(j for j, c in enumerate(tape) if c)
        after = ''.join(map(str, tape[first:start]))
        k1, off, w1 = toprun(after)
        good = k1 >= k0 - 2 and w1 in ZERO
        worst = min(worst, k1 - i)
        ok += good
        print('%4d  before %4d x %s  after %4d x %s (steps %d)%s' % (i, k0, w0, k1, w1, t, '' if good else '  CHECK'))
    print('overflows: %d; top run back as digits 0, at least k - 2 of them: %d; after it, length >= overflow number + %d'
          % (len(lines), ok, worst))


if __name__ == '__main__':
    main(sys.argv[1])
