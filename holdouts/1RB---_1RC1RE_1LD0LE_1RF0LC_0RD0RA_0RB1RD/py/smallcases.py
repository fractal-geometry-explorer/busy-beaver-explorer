"""The stacks the map phi does not cover, as the random-residue model meets them, and what the machine does there.

  python3 py/smallcases.py first BOUND      the uncovered stacks of the model (upper stacks up to BOUND cells), in the
                                           order of the fewest random events needed to reach them
  python3 py/smallcases.py widen [N]       phi with the bounds of the carry lowered to "a level left with zero ones"
                                           (i >= -1 below), checked against the plain machine on N random stacks
  python3 py/smallcases.py table           level 1 = (2, N) over a short level (2, c), c <= 4, over a few lower
                                           stacks: the stack when level 1 is next rebuilt, for N = 40, 42, ..., 50

In the carry (lean/Stack.lean) a passed level of two ones with c units leaves a region r = c - 1, and the return
writes 2i + 2 ones for that level with i = r - 5 (r - 3 under a trip of the bottom level).  phi asks i >= 0; the
machine follows the same formula for i = -1 too (a level with zero ones and six units), which `widen` checks.  For
i <= -2 the return runs into the levels it has just rebuilt and a smaller phase runs there (the nested case).
"""
import random
import sys
from collections import deque

import stackmap as S
from stackmap import plain_next, phi, why

BIG = 10 ** 40


def cells(upper):
    return sum(n + 2 * m + 1 for n, m in upper)


def first(bound):
    start = ()
    seen = {start}
    q = deque([(start, 0)])
    unc = []
    while q:
        u, d = q.popleft()
        for x in range(3):
            s = [(3 * BIG + x, BIG)] + list(u)
            for _ in range(1000):
                out = phi(s)
                if out is None:
                    unc.append((d + 1, s))
                    break
                if out[0][0] >= BIG // 10:
                    new = tuple(out[1:])
                    if cells(new) <= bound and new not in seen:
                        seen.add(new)
                        q.append((new, d + 1))
                    break
                s = out
    sh = lambda v: 'N' if v > 10 ** 6 else v  # noqa: E731
    print(f"{len(seen)} upper stacks of at most {bound} cells, {len(unc)} uncovered stacks met")
    for d, s in sorted(unc, key=lambda t: t[0])[:30]:
        print(f"after {d} random events: {[(sh(a), sh(b)) for a, b in s]}  ({why(s)})")


def widen(n):
    def bot(bt, rs):
        if not rs:
            return None
        r, rs = rs[0], rs[1:]
        if bt[0] == 'trip':
            _, k, c, s = bt
            return (S.bump(k, c + 7, s), r - 3, rs) if r >= 2 else None
        _, c, s = bt
        return (S.glue(2 * c + 4, 6, s), r - 5, rs) if r >= 4 else None

    def retall(done, i, rs):
        while True:
            if not rs:
                return [(2 * i + 6, 3)] + done
            if rs[0] < 4:
                return None
            if len(rs) == 1:
                return [(2 * (rs[0] - 5) + 6, 3), (2 * i + 2, 6)] + done
            done, i, rs = [(2 * i + 2, 6)] + done, rs[0] - 5, rs[1:]
    S.bot, S.retall = bot, retall
    return S.check(n)


def table():
    def until_big(s, n):
        cur = s
        for _ in range(10000):
            _st, cur = plain_next(cur, 10 ** 8)
            if not isinstance(cur, list):
                return cur
            if cur[0][0] >= n or (cur[0] == (0, 0) and len(cur) > 1 and cur[1][0] >= n):
                return cur
        return 'no rebuild'
    for c in range(5):
        for rest in ([], [(4, 6)], [(0, 12)], [(0, 12), (3, 9)]):
            outs = [until_big([(2, n), (2, c)] + rest, n) for n in range(40, 52, 2)]
            print(f"(2,N) (2,{c}) {rest}: N=40: {outs[0]}, N=50: {outs[-1]}")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "first"
    if cmd == "first":
        first(int(sys.argv[2]) if len(sys.argv) > 2 else 40)
    elif cmd == "widen":
        random.seed(1)
        sys.exit(1 if widen(int(sys.argv[2]) if len(sys.argv) > 2 else 20000) else 0)
    elif cmd == "table":
        table()
