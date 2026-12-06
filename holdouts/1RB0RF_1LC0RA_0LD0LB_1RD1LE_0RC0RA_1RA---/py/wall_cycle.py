"""A wall (a `1 1` separator left behind by a merger) in 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---, run symbolically.

Starts from a C visit whose fifth block is a single `10` (a pair about to merge), runs it to step N1 (by then a wall
has formed), then makes the two blocks left of the wall variables (c, a), puts an unknown tape W in front of them,
and runs N2 more steps with bbtools.symtm. If W is never read and no case split is needed, that stretch of the run
holds for all values of c and a, and the script prints how the blocks changed.

usage: python3 wall_cycle.py [N1 N2]      (default 5740 2050: one cycle of the zone right of the wall)
"""
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools.symtm import Config, run, Rep, Lin, Blank, Ctx, canon  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

M = '1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---'
m = Machine.parse(M)
TAB = {(s, b): m.table[s][b] for s in range(6) for b in range(2)}
START = '1 0 (10)^40 0 (10)^40 0 (10)^40 0 (10)^41 0 (10)^1 0 (10)^43 0 (10)^40 0 (10)^45 0 (10)^32 1'


def expand(s):
    return [int(c) for c in re.sub(r'\((\d+)\)\^(\d+)', lambda x: x.group(1) * int(x.group(2)), s).replace(' ', '')]


def main(n1, n2):
    tape = [0] * 100 + expand(START) + [0] * 100000
    pos, st = 101, 2
    for _ in range(n1):
        w, d, q = TAB[(st, tape[pos])]
        tape[pos] = w
        pos += 1 if d == 1 else -1
        st = q
    s = ''.join(map(str, tape))
    hi = len(s.rstrip('0'))
    L, R = s[:pos], s[pos:hi]
    b2, b1 = list(re.finditer(r'(?:10)+', L))[-2:]
    print('concrete at step', n1, ': ...', L[b2.start() - 1:], f'{"ABCDEF"[st]}>', R[:40], '...')
    c0, a0 = (b2.end() - b2.start()) // 2 - 3, (b1.end() - b1.start()) // 2 - 10
    left = ([Ctx('W')] + [int(x) for x in L[b2.start() - 1:b2.start()]] + [Rep((1, 0), Lin(3, {'c': 1}))]
            + [int(x) for x in L[b2.end():b1.start()]] + [Rep((1, 0), Lin(10, {'a': 1}))] + [int(x) for x in L[b1.end():]])
    cfg = Config(left, st, [int(x) for x in R] + [Blank()])
    print('symbolic start:', ' '.join(map(str, canon(cfg.left)))[-60:], f'{"ABCDEF"[st]}>', '…',
          f'(c = {c0}, a = {a0} in the real run)')
    run(m, cfg, lambda c: c.steps.k >= n2 and not c.steps.c, max_moves=10 ** 7)
    print('after', cfg.steps, 'steps (the same for all c, a; W not read):')
    print('   ', ' '.join(map(str, canon(cfg.left)))[-90:], f'{"ABCDEF"[cfg.state]}>')


if __name__ == '__main__':
    a = sys.argv[1:]
    main(int(a[0]) if a else 5740, int(a[1]) if len(a) > 1 else 2050)
