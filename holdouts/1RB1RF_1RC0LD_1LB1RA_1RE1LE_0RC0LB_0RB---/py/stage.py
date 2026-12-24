"""stage.py: the generated parts of lean/StagePieces.lean and lean/Ladder.lean, and the length condition along the runs.

    python3 py/stage.py pieces          print lean/StagePieces.lean (the turns at the right end; bbtools.symtm.prove)
    python3 py/stage.py rungs [N]       print the theorems rung0 ... rung(N-1) of lean/Ladder.lean (default 8)
    python3 py/stage.py safe [N]        the condition Ladder.Safe on N stages (default 30000) of the three runs from
                                        blank tape, by the map of ladder.py

A visit starts with the head in B on the 0 between the prefix and (010)^c.  It is over when the head stands in B, for the
first time, on a cell it has not visited, 3c cells to the right: from there it sweeps on over (010)^k for every k.  So c
is found by a run in which the triples go on forever.

`safe` uses the needed length K of the chain of visits as proved in Lean for rungs 0 to 7 and -3 C_i/4 + 200 beyond
(C_i the constant of the rung in ladder.py).  From the definitions, K = -3 C_i/4 + 17 + 3a/4 + 6 (visits + idle sweeps) + (sum of the r); on
rungs 0 to 11 there are at most 3 visits, no idle sweep, and a, r <= 2.  So 200 is a margin, not a proved bound.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "..", "..", "tools", "py")]
from ladder import MACHINE, Ladder  # noqa: E402

ONES = '(111)^k'
# the right end for each form: head and cells left of it, cells right of it
END = {'s0': ('0 C>', ''), 's3': ('0 1 1 1 C>', ''), 't0': ('B>', '1 1 0 1 '), 't1': ('B>', '0 1 0 1 0 1 '),
       't2': ('B>', '0 1 0 0 1 '), 'one': ('B>', '1 '), 'z1': ('B>', '0 1 ')}
# the next form and the change of the main block
NEXT = {'s0': (4, 'one'), 's3': (1, 't0'), 't0': (-2, 't1'), 't1': (1, 't2'), 't2': (7, 'one'), 'one': (-2, 'z1'), 'z1': (4, 'one')}
# main block divisible by 3: triples before, 1s added in front of the marker, triples after
LAST = {'s0': (1, 4, 1), 's3': (4, 16, 1), 't0': (3, 12, 1), 't1': (2, 8, 2), 't2': (1, 4, 2), 'z1': (1, 4, 1)}

HEAD = """import Rules

/-! # Pieces of the stage map: turns at the right end

Written by `py/stage.py pieces` (`bbtools.symtm.prove`); do not edit by hand.  Every statement holds for every `k` and
every tape `L`.  The suffix names the tail right of the head (`Tl` in `Stage.lean`); `w_`, `r_`, `f_` are the cases
`n = 2, 1, 0 mod 3` of the main block, `q_` the two cases of `r_` that need one more sweep, and `zero`, `three` the
two ends of the last zig-zag. -/

namespace H65352

open TM

set_option linter.unusedVariables false
"""


def pw(w, k):
    return '(%s)^k' % w + ('+%d' % k if k else '')


def pieces():
    from bbtools.symtm import prove
    out = []

    def add(name, a, b):
        out.append(prove(MACHINE, name, a, b, count_first=True, rotate=True)[0])

    def hub(k, r, t):
        return 'L 0 %s %s%s %s0^inf' % (pw('111', k), '1 ' * r, END[t][0], END[t][1])
    for t, (d, u) in NEXT.items():
        add('w_' + t, hub(0, 2, t), 'L B> 0 %s %s0^inf' % (pw('010', (2 + d) // 3), END[u][1]))
        if d > 0:
            add('r_' + t, hub(0, 1, t), hub((1 + d) // 3, 2, u))
        if t in LAST:
            k, a, j = LAST[t]
            add('f_' + t, hub(k, 0, t), 'L %s0 %s B> 1 0^inf' % ('1 ' * a, pw('111', j)))
    for t in ('t0', 'one'):
        add('q_' + t, hub(1, 1, t), 'L 0 C> 1 0 (010)^k %s0^inf' % END[NEXT[t][1]][1])
    add('zero', 'L 0 B> 1 0^inf', 'L 1 0 C> 0 0^inf')
    add('three', 'L 0 1 1 1 B> 1 0^inf', 'L 1 1 1 1 1 0 1 1 1 C> 0 0^inf')
    print(HEAD + '\n' + '\n'.join(out) + '\nend H65352')


TABLE = [[None if MACHINE[7 * i + 3 * b + 2] == '-' else
          (int(MACHINE[7 * i + 3 * b]), 1 if MACHINE[7 * i + 3 * b + 1] == 'R' else -1, ord(MACHINE[7 * i + 3 * b + 2]) - 65)
          for b in (0, 1)] for i in range(6)]


def visit(P):
    """The visit to the prefix with blocks P (nearest first): steps, blank cells used, triples, new prefix, r; or None (halt)."""
    cells = [c for a in P for c in [1] * a + [0]]
    base = len(cells) + 20 + 3 * sum(P)
    t = [0] * (base - len(cells)) + cells[::-1] + [0]
    p = lo = far = base; s = 1; n = 0
    while True:
        if p == len(t):
            t += [0, 1, 0] * 10
        if p > far:
            far = p
            if s == 1 and (p - base - 1) % 3 == 0:
                break
        q = TABLE[s][t[p]]
        if q is None:
            return None
        t[p] = q[0]; p += q[1]; s = q[2]; n += 1; lo = min(lo, p)
        assert p >= 0
    blocks = [len(x) for x in ''.join(map(str, t[:p][::-1])).split('0')]
    while blocks and not blocks[-1]:
        blocks.pop()
    return n, max(0, base - lo - len(cells)), (p - base - 1) // 3, blocks[1:], blocks[0]


def rungs(count):
    P = []
    for i in range(count):
        X, rows = P, []
        while not rows or rows[-1][4] % 3:
            v = visit(X)
            if v is None:
                print('-- rung %d halts' % i); return
            rows.append(v); X = v[3]
        K, g, l = 12, 0, 0
        for (_, _, c, _, r) in rows[::-1]:
            if r % 3 == 1:
                K += 5; g += 4
            K, g, l = K + 3 * c + 5, g + 4 + 4 * r, l + 12 * c
        print('theorem rung%d : Climb (pre %s) 2 (pre %s) %d %d %d :=\n  chain_ok [%s] _ _ _ _ _\n    (by %s)\n' % (
            i, P, X, K, g, l, ', '.join('(%d, %d, %d, %s, %d)' % v for v in rows), 'decide +kernel' if i < 5 else 'native_decide'))
        P = X[1:]


NEED = [20, 61, 58, 83, 465, 826, 470, 611]     # K of rung0 ... rung7 in lean/Ladder.lean


def safe(count):
    L = Ladder(900); L.need(75)
    for start, i, M in (('A', 1, 27), ('D', 1, 167), ('C', 0, 1034)):
        low = None; top = 0
        for k in range(count):
            r = M % 3
            need = 12 if r == 0 else (NEED[i] if i < len(NEED) else -3 * L.C[i] // 4 + 200) + (5 if r == 1 else 0)
            if M < need:
                print('start %s: stage %d, rung %d: main block too short' % (start, k, i)); break
            if low is None or M * low[1] < low[0] * need:
                low = (M, need, k, i)
            top = max(top, i)
            P, M = L.map(i, M); i = L.P.index(P)
        else:
            print('start %s: condition holds at %d stages, main block %d digits, highest rung %d; least main block / needed length '
                  '%.2f (stage %d, rung %d)' % (start, count, len(str(M)), top, low[0] / low[1], low[2], low[3]))


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['pieces']:
        pieces()
    elif a[:1] == ['rungs']:
        rungs(int(a[1]) if len(a) > 1 else 8)
    elif a[:1] == ['safe']:
        safe(int(a[1]) if len(a) > 1 else 30000)
    else:
        sys.exit(__doc__)
