"""One cycle of 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---, run symbolically from a real C visit to the left end.

Takes two consecutive lines of the output of c/cvisits.c.  Every block (10)^n of the first tape with n >= T becomes
(10)^(x_i + T) for a fresh variable x_i; the rest of the tape (short blocks, the right end) stays as it is.  The
symbolic run (bbtools.symtm: single steps and shift rules over repeats) goes until the next C visit, so its result
holds for every value of the variables.  The script prints the steps as a formula, checks that with the real values
the result is the second tape (cell for cell) and the real step count, and prints the block list of the result.

usage: python3 cycle_symbolic.py visits.txt LINE [T]     (LINE counts from 0; T = 6 by default)
Example: line 18 of the visits to 2*10^9 steps (step 19,806,862) has 22 blocks of at least 6; each comes back
changed by -1, +2, -2, +2, ... (from (10)^(x0+6) 0 (10)^(x1+6) ... to (10)^(x0+5) 0 (10)^(x1+8) 0 (10)^(x2+4) ...).
"""
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools import symtm  # noqa: E402
from bbtools.symtm import Rep, Blank, Lin, lin, Config  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

M = Machine.parse('1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---')


def config(s, off, T):
    left = [Blank()] + [int(c) for c in s[:off]]
    rest = s[off:].rstrip('0')
    right, env, i = [], {}, 0
    for k, mt in enumerate(re.finditer(r'(?:10){%d,}' % T, rest)):
        right.extend(int(c) for c in rest[i:mt.start()])
        v = f'x{k}'
        env[v] = (mt.end() - mt.start()) // 2 - T
        right.append(Rep((1, 0), Lin(T, {v: 1})))
        i = mt.end()
    right.extend(int(c) for c in rest[i:])
    right.append(Blank())
    return Config(left, 2, right), env


def value(e, env):
    e = lin(e)
    return e.k + sum(a * env[v] for v, a in e.c.items())


def cells(seq, env):
    out = []
    for t in seq:
        if isinstance(t, int):
            out.append(str(t))
        elif isinstance(t, Rep):
            out.append(''.join(map(str, t.word)) * value(t.n, env))
    return ''.join(out)


def blocks(seq):
    """The tokens as (10)^e runs and single cells: (01)^e is re-read as 0 (10)^(e-1) 1, and cells 1 0 next to a
    run, and neighbouring runs, are merged into it."""
    out = []
    for t in seq:
        if isinstance(t, Rep) and t.word == (1, 0):
            out.append(('R', lin(t.n)))
        elif isinstance(t, Rep) and t.word == (0, 1):
            out += [0, ('R', lin(t.n) - 1), 1]
        elif isinstance(t, int):
            out.append(t)
    changed = True
    while changed:
        changed, res, i = False, [], 0
        while i < len(out):
            x = out[i]
            if isinstance(x, tuple) and res and isinstance(res[-1], tuple):
                res[-1] = ('R', res[-1][1] + x[1]); changed = True
            elif isinstance(x, tuple) and len(res) >= 2 and res[-2] == 1 and res[-1] == 0:
                res[-2:] = [('R', x[1] + 1)]; changed = True
            elif x == 1 and i + 1 < len(out) and out[i + 1] == 0 and res and isinstance(res[-1], tuple):
                res[-1] = ('R', res[-1][1] + 1); i += 1; changed = True
            else:
                res.append(x)
            i += 1
        out = res
    return ' '.join(f'(10)^{x[1]}' if isinstance(x, tuple) else str(x) for x in out)


def main(path, line, T=6):
    rows = [l.split() for l in open(path)]
    n0, off, s = rows[line]
    n1, off1, s1 = rows[line + 1]
    cfg, env = config(s, int(off), T)
    count = [0]

    def stop(c):
        count[0] += 1
        return count[0] > 50 and c.state == 2 and len(c.left) == 2 and isinstance(c.left[0], Blank) and c.left[1] == 1

    symtm.run(M, cfg, stop, max_moves=10 ** 6)
    tape = cells(cfg.left, env) + cells(cfg.right, env)
    print(f'{len(env)} blocks as variables (block >= {T}); steps {cfg.steps}')
    print(f'with the real values: {value(cfg.steps, env)} steps (real {int(n1) - int(n0)}), '
          f'tape {"equal" if tape.rstrip("0") == s1.rstrip("0") else "DIFFERENT"} to the next visit')
    print('result:', blocks(cfg.right))


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 6)
