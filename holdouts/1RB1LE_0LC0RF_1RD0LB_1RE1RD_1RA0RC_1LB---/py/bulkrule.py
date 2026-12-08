"""What can kill a freshly born touching 1 (README.md, "What the bulk has to deliver", brainstorm-20-dec08 item 4).

A touching single 1 (`1_0`) is the halting ingredient of the right-end layer (`2j 1_0` in a first slot halts).  In the
tails reached with every parity input it only occurs in six birth windows (`windows`), always as `... 1 1_0 1$`.
This script puts every left side w (tokens from BODY, up to L of them, with or without a leading partner 1) in
front of each window and asks whether some parity sequence reaches a halt within D round trips (the round trip G
is the exact machine, endlaws.FastModel; both parities are tried at every round trip).

  python3 .../py/bulkrule.py windows                  # the windows of the tails that contain 1_0 (BFS, every parity)
  python3 .../py/bulkrule.py doom D L [none|local]    # doomed left sides; `local` keeps only left sides where
                                                      #   3_0 is followed by an even group, 3_2 by an odd group,
                                                      #   3_2 follows a 1, and no three even groups are adjacent
  python3 .../py/bulkrule.py classify D L             # with no restriction: which local rule each doomed left side breaks
  python3 .../py/bulkrule.py fuses N                  # fuse = no s at an odd letter position (lean/Fuse.lean), on BFS tails

Results (8 Dec 2026, machine 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---):
  classify 8 4:    2,856 doomed left sides of 193,260; every one has a 3_0 followed by a non-even token or an
                   even group followed by 3_2.
  doom 8 5 local:  none of 872,448 is doomed.
"""
import collections
import functools
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from endlayer import END, MACHINES, fmt, parse, regular, split  # noqa: E402
from endlaws import FastModel, bfs  # noqa: E402

WINDOWS = ['5 3 5 1 1_0 1$', '3 7 1 1 1_0 1$', '9 3 5 1 1_0 1$', '3 3 5 1 1_0 1$', '1 3 1 1 1_0 1$', '3 3 1 1 1_0 1$']
BODY = [(1, 3), (3, 3), (5, 3), (7, 3), (9, 3), (2, 3), (4, 3), (6, 3), (8, 3), (3, 0), (3, 2)]
MAXTOK = 20


def even(x):
    return x[1] == 3 and x[0] % 2 == 0


def local_ok(t):
    for a, b in zip(t, t[1:]):
        if a == (3, 0) and not even(b):
            return False
        if a == (3, 2) and not regular(b):
            return False
        if b == (3, 2) and a != (1, 3):
            return False
    for a, b, c in zip(t, t[1:], t[2:]):
        if even(a) and even(b) and even(c):
            return False
    return True


def broken(t):
    out = set()
    for a, b in zip(t, t[1:]):
        if a == (3, 0) and not even(b):
            out.add('3_0 then not even')
        if a == (3, 2) and not regular(b):
            out.add('3_2 then not odd')
        if b == (3, 2) and even(a):
            out.add('even then 3_2')
        if b == (3, 2) and a != (1, 3) and not even(a):
            out.add('3_2 after an odd group other than 1')
    for a, b, c in zip(t, t[1:], t[2:]):
        if even(a) and even(b) and even(c):
            out.add('three even groups')
    return tuple(sorted(out)) or ('none',)


class Doom:
    def __init__(self, M):
        self.M = M

    @functools.lru_cache(maxsize=None)
    def __call__(self, t, k):
        """Round trips to a halt (some parity sequence, at most k more), -1 if none, None if the model is left."""
        U = self.M.G(t)
        if U == 'HALT':
            return 0
        if isinstance(U, str):
            return None
        if k == 0:
            return -1
        for y in (0, 1):
            n = split(U, y)
            if len(n) > MAXTOK:
                continue
            d = self(n, k - 1)
            if d is not None and d >= 0:
                return d + 1
        return -1


def doomed(M, D, L, restrict):
    doom = Doom(M)
    res, total = [], 0
    for win in WINDOWS:
        suf = parse(win)
        for n in range(L + 1):
            for w in itertools.product(BODY, repeat=n):
                for lead in ((), ((1, 3),)):
                    t = lead + tuple(w) + suf
                    if restrict == 'local' and not local_ok(t):
                        continue
                    total += 1
                    d = doom(t, D)
                    if d is not None and d >= 0:
                        res.append((t, d))
    return res, total


def odds_zero_prefix(gs):
    """Letters of a stretch of odd groups (s = 1); length of the leading run with no s at an odd position."""
    z = []
    for m in gs:
        z += [1] + [0] * ((m - 1) // 2)
    n = 0
    while 2 * n + 1 < len(z) and z[2 * n + 1] == 0:
        n += 1
    return n


def main(argv):
    M = FastModel(MACHINES[0])
    cmd = argv[0] if argv else 'windows'
    if cmd == 'windows':
        c = collections.Counter()
        for t in bfs(M, int(argv[1]) if len(argv) > 1 else 300000):
            if (1, 0) in t:
                i = t.index((1, 0))
                c[fmt(t[max(0, i - 4):])] += 1
        for k, v in c.most_common():
            print(v, k)
    elif cmd in ('doom', 'classify'):
        D, L = int(argv[1]), int(argv[2])
        restrict = argv[3] if len(argv) > 3 else 'none'
        res, total = doomed(M, D, L, 'none' if cmd == 'classify' else restrict)
        print(f'{len(res)} doomed left sides of {total} (D = {D}, L = {L}, {restrict})')
        if cmd == 'classify':
            c = collections.Counter(broken(t) for t, _ in res)
            for k, v in c.most_common():
                print(v, k)
        else:
            for t, d in res[:40]:
                print(d, fmt(t))
    elif cmd == 'fuses':
        # longest fuse right behind an even group of size 2 (mod 4), in letters, over BFS tails
        c = collections.Counter()
        for t in bfs(M, int(argv[1]) if len(argv) > 1 else 100000):
            for i, x in enumerate(t):
                if even(x) and x[0] % 4 == 2:
                    gs = []
                    for y in t[i + 1:]:
                        if not regular(y):
                            break
                        gs.append(y[0])
                    if gs:
                        c[odds_zero_prefix(gs)] += 1
        print('leading run without s at odd positions, behind an even group = 2 (mod 4):', sorted(c.items()))
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
