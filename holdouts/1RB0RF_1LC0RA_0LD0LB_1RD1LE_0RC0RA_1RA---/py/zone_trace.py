"""Block list of 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- every EVERY steps, from a made-up starting tape.

usage: python3 zone_trace.py START STEPS EVERY [FROM]
START is a tape like '1 0 (10)^40 0 (10)^41 0 (10)^1 0 (10)^43 0 (10)^32 1'; the head starts on its second cell in
state C, as at a visit of C to the left end. Blocks of 10s are printed as their lengths; a single 0 between two blocks
is not shown, any other junction is shown in brackets ([1] is a `1 1` wall, [00] a double 0).
Example (the wall life cycle in the README, about a minute):
  python3 zone_trace.py '1 0 (10)^40 0 (10)^40 0 (10)^40 0 (10)^41 0 (10)^1 0 (10)^43 0 (10)^40 0 (10)^45 0 (10)^32 1' 610000 5000
"""
import re
import sys

T = {('A', 0): (1, 1, 'B'), ('A', 1): (0, 1, 'F'), ('B', 0): (1, -1, 'C'), ('B', 1): (0, 1, 'A'),
     ('C', 0): (0, -1, 'D'), ('C', 1): (0, -1, 'B'), ('D', 0): (1, 1, 'D'), ('D', 1): (1, -1, 'E'),
     ('E', 0): (0, 1, 'C'), ('E', 1): (0, 1, 'A'), ('F', 0): (1, 1, 'A')}


def expand(s):
    return re.sub(r'\((\d+)\)\^(\d+)', lambda m: m.group(1) * int(m.group(2)), s).replace(' ', '')


def desc(tape):
    s = ''.join(map(str, tape)).strip('0')
    out, i = [], 0
    for mm in re.finditer(r'(?:10)+', s):
        j = s[i:mm.start()]
        if j != '0' and i > 0:
            out.append('[' + j + ']')
        out.append(str((mm.end() - mm.start()) // 2))
        i = mm.end()
    if s[i:]:
        out.append('[' + s[i:] + ']')
    return ' '.join(out)


def main(start, n_max, every, s0):
    tape = [0] * 100 + [int(c) for c in expand(start)] + [0] * 300000
    pos, st, n = 101, 'C', 0
    while n < n_max:
        if n >= s0 and n % every == 0:
            print(n, 'head', pos - 100, st, '|', desc(tape))
        b = tape[pos]
        if (st, b) not in T:
            print('HALT', n)
            return
        w, d, q = T[(st, b)]
        tape[pos] = w
        pos += d
        st = q
        n += 1


if __name__ == '__main__':
    a = sys.argv[1:]
    main(a[0], int(a[1]), int(a[2]), int(a[3]) if len(a) > 3 else 0)
