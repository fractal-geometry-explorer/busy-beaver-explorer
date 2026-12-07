"""Birth and death of a wall in 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- (concrete runs, heuristic).

Start: the left end G a b at the start of pass R1 (state B), then R1 pairs (x, y), (P, q), (z, w) and a right end
(10)^c 1. With P = 0 or 1 the pair (P, q) cannot pass the glue R1 -> L1, and a wall is born. The script looks for
the wall-zone anchor H W n a b of lean/WallCycle.lean (state A at the start of pass R2) and for the left-end anchor
G (state B at the start of pass R1, with the R1 pairs read off the tape).

usage:
  python3 py/wall_birth.py birth SEED N        # N random starts: check n, a, b = y-1+P, q-4+P, z-12-P at birth
  python3 py/wall_birth.py trace a b x y P q z w c STEPS   # print every G and H anchor
"""
import re
import sys

T = {('A', 0): (1, 1, 'B'), ('A', 1): (0, 1, 'F'), ('B', 0): (1, -1, 'C'), ('B', 1): (0, 1, 'A'),
     ('C', 0): (0, -1, 'D'), ('C', 1): (0, -1, 'B'), ('D', 0): (1, 1, 'D'), ('D', 1): (1, -1, 'E'),
     ('E', 0): (0, 1, 'C'), ('E', 1): (0, 1, 'A'), ('F', 0): (1, 1, 'A')}
HRE = re.compile(r'((?:10)*)1100101010((?:10)*)(?:01){12}((?:01)*)0100101$')
GRE = re.compile(r'^100((?:01)*)(?:01){7}0((?:01)*)(?:01){5}011$')
PR1 = re.compile(r'((?:10)*)0((?:10)+)0')


def bits(s):
    return [int(c) for c in s.replace(' ', '')]


def start(a, b, x, y, P, q, z, w, c):
    left = bits('1 0 0' + ' 0 1' * a + ' 0 1' * 7 + ' 0' + ' 0 1' * b + ' 0 1' * 5 + ' 0 1 1')
    right = bits(''.join(' 1 0' * k + ' 0' for k in (x, y, P, q, z, w)) + ' 1 0' * c + ' 1')
    return left, right


def r1pairs(r):
    out, i = [], 0
    while (mm := PR1.match(r, i)):
        out.append((len(mm.group(1)) // 2, len(mm.group(2)) // 2 - 1))
        i = mm.end()
    return out


def anchors(par, steps, stop_at_H=False):
    left, right = start(*par)
    tape = [0] * 4000 + left + right + [0] * 8000
    h, st = 4000 + len(left), 'B'
    for s in range(steps):
        if st == 'A' and tape[h - 7:h] == [0, 1, 0, 0, 1, 0, 1]:
            mm = HRE.search(''.join(map(str, tape[:h])).lstrip('0'))
            if mm and mm.group(1):
                yield s, 'H', (len(mm.group(1)) // 2, len(mm.group(2)) // 2, len(mm.group(3)) // 2)
                if stop_at_H:
                    return
        if st == 'B' and tape[h - 3:h] == [0, 1, 1]:
            mm = GRE.match(''.join(map(str, tape[:h])).lstrip('0'))
            if mm:
                yield s, 'G', (len(mm.group(1)) // 2, len(mm.group(2)) // 2,
                               r1pairs(''.join(map(str, tape[h:])).rstrip('0')))
        if (st, tape[h]) not in T:
            yield s, 'HALT', ()
            return
        wr, d, st = T[(st, tape[h])]
        tape[h] = wr
        h += d


def main():
    if sys.argv[1] == 'birth':
        import random
        random.seed(int(sys.argv[2]))
        bad = 0
        for _ in range(int(sys.argv[3])):
            p = [random.randint(8, 20), random.randint(8, 20), random.randint(12, 60), random.randint(14, 60),
                 random.choice((0, 1)), random.randint(14, 60), random.randint(16, 60), random.randint(12, 60),
                 random.randint(200, 300)]
            got = [r for r in anchors(p, 2 * 10 ** 6, True) if r[1] == 'H']
            pred = (p[3] - 1 + p[4], p[5] - 4 + p[4], p[6] - 12 - p[4])
            ok = bool(got) and got[0][2] == pred
            bad += not ok
            print(p, 'H at step', got[0][0] if got else None, got[0][2] if got else None, 'ok' if ok else 'MISMATCH')
        print('mismatches:', bad)
    else:
        par = [int(v) for v in sys.argv[2:11]]
        for s, k, v in anchors(par, int(sys.argv[11])):
            print(s, k, *v)


if __name__ == '__main__':
    main()
