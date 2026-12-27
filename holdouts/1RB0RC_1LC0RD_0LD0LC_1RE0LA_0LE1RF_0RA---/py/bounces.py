"""Which bounce each sweep meets, and which theorem of lean/Sweep.lean covers it.

At a sample point marked ^ the tape starts with a wall (after an overflow); otherwise a sweep crosses the first run of blocks `1000` and every wall `10011` after it (`right_pass`), then *bounces* at what
comes next, with a block (P) or a crossed wall (M) on its left. This script runs ../c/ctx.c to count the contexts at
every sample point of the run from blank tape, then finds for each the shortest piece of tape that settles the bounce
(a run on known cells only that comes back in state A with `101` on its left and `00` on its right) and names the
Lean theorem for it.

usage: python3 bounces.py STEPS      (10^10 steps: about 35 s)
       python3 bounces.py FILE       (a saved output of `c/ctx STEPS 40`)
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
T = {('A', 0): (1, 1, 'B'), ('A', 1): (0, 1, 'C'), ('B', 0): (1, -1, 'C'), ('B', 1): (0, 1, 'D'), ('C', 0): (0, -1, 'D'),
     ('C', 1): (0, -1, 'C'), ('D', 0): (1, 1, 'E'), ('D', 1): (0, -1, 'A'), ('E', 0): (0, -1, 'E'), ('E', 1): (1, 1, 'F'),
     ('F', 0): (0, 1, 'A')}
LEFT = {'P': [0, 1, 0, 1] * 6, 'M': [1, 0, 1, 0, 1] + [0, 1, 0, 1] * 5}
LEAN = {('M', '0'): 'sweep_m0 (1001, 1001100, 100110 and merger words)', ('P', '100101000'): 'chain_w4',
        ('P', '0'): 'sweep_z, sweep_z0', ('P', '1001010011'): 'chain_w4w3', ('P', '10010100101000'): 'chain_w4w4',
        ('M', '11'): 'chain_one1', ('P', '11'): 'chain_one1', ('M', '100101000'): 'chain_w4',
        ('M', '101000'): 'chain_m101', ('P', '1001 then blank tape (overflow)'): 'sweep_overflow',
        ('^', '1001 1000 (the tape starts with the wall left by an overflow)'): 's_hat',
        ('P', '1001000 (overflow inside the tape)'): 'sweep_overflow_000',
        ('M', '1001000 (overflow inside the tape)'): 'sweep_overflow_000',
        ('P', '10010101000 (overflow inside the tape)'): 'sweep_overflow_010',
        ('M', '10010101000 (overflow inside the tape)'): 'sweep_overflow_010'}


def settle(lt, rest):
    """Shortest prefix of rest that settles the bounce: (steps, left cells used, prefix, cells after) or None."""
    for k in range(len(rest) + 1):
        tape = {}
        for i, b in enumerate(LEFT[lt]): tape[-1 - i] = b
        for i, b in enumerate([0, 0, 0] + [int(x) for x in rest[:k]]): tape[i] = b
        p, s, n, mod = 0, 'D', 0, set()
        while True:
            if n > 0 and s == 'A' and [tape.get(p - 1), tape.get(p - 2), tape.get(p - 3), tape.get(p), tape.get(p + 1)] == \
                    [1, 0, 1, 0, 0] and all(i >= p - 3 for i in mod) and p - 3 in (0, {'P': -4, 'M': -5}[lt]):
                return n, p - 3, rest[:k], ''.join(str(tape[i]) for i in range(p + 2, k + 3))
            if p not in tape or (s, tape[p]) not in T or n > 3000:
                break
            w, m, s2 = T[(s, tape[p])]
            if w != tape[p]: mod.add(p)
            tape[p], p, s, n = w, p + m, s2, n + 1
    return None


if __name__ == '__main__':
    src, exe = os.path.join(HERE, '..', 'c', 'ctx.c'), os.path.join(HERE, '..', 'c', 'ctx')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.check_call(['gcc', '-O2', '-o', exe, src])
    if sys.argv[1].isdigit():
        out = subprocess.check_output([exe, sys.argv[1], '40']).decode()
    else:  # a saved output of c/ctx
        out = open(sys.argv[1]).read()
    groups, total = {}, 0
    for line in out.splitlines():
        m = re.match(r'\s*(\d+)\s+([PM^]) (\S+)', line)
        if not m: continue
        n, lt, rest = int(m.group(1)), m.group(2), m.group(3)
        total += n
        r = settle(lt, rest.rstrip('.')) if lt != '^' else None
        if lt == '^' and rest.startswith('000'):
            key = ('^', '1001 1000 (the tape starts with the wall left by an overflow)')
        elif lt == 'P' and rest == '1001.':
            key = ('P', '1001 then blank tape (overflow)')
        elif not r and lt in 'PM' and rest.startswith('1001000'):
            key = (lt, '1001000 (overflow inside the tape)')
        elif not r and lt in 'PM' and rest.startswith('10010101000'):
            key = (lt, '10010101000 (overflow inside the tape)')
        else:
            key = (lt, r[2]) if r else (lt, rest[:16] + ' (not local: the end of the tape, or a phase shift)')
        groups.setdefault(key, [0, r])[0] += n
    covered = 0
    for (lt, u), (n, r) in sorted(groups.items(), key=lambda x: -x[1][0]):
        name = LEAN.get((lt, u), '-')
        if name != '-': covered += n
        print('%8d  %s %-24s %-28s %s' % (n, lt, u, ('%d steps, -> 1%s' % (r[0], r[3])) if r else '', name))
    print('sweeps: %d, covered by a theorem of lean/Sweep.lean: %d' % (total, covered))
