"""A closed tape language with exact end words: the window language of bbtools.ctl, refined at the blank ends.

Each side of the head (read outward from the head, nearest cell first) is abstracted either as
  ('E', w)     the exact word w of at most L cells, then blank tape, or
  ('I', v, e)  a window v of K cells next to the head, any cells allowed by the window set in between, and the exact
               last L cells e before the blank tape (so the end word is remembered while the head is away).
The windows grow from the blank start until nothing new is needed, as in bbtools.ctl.search.  A closed set with no
halting abstract configuration would show that the machine never halts; this is a search tool, not a certificate
(nothing here is checked in Lean).

Written for the left-end question of 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- (6 December 2026): with K <= 6 the
halting abstract configurations sit inside the tape, and with K = 7, L = 10 the set was still growing at 4.6 million
abstract configurations, so the left end alone does not settle the question.

usage: python3 endctl.py MACHINE K L_LEFT L_RIGHT [LIMIT]
"""
import sys
from collections import deque


def parse(machine):
    table = []
    for row in machine.split('_'):
        cells = []
        for b in range(2):
            t = row[3 * b:3 * b + 3]
            cells.append(None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65))
        table.append(cells)
    return table


class Side:
    def __init__(self, K, L):
        self.K, self.L = K, L
        self.windows, self.need, self.cache, self.byprefix = set(), set(), {}, {}

    def pops(self, st):
        r = self.cache.get(st)
        if r is not None:
            return r
        if st[0] == 'E':
            w = st[1]
            r = [(0, st)] if not w else [(w[0], ('E', w[1:]))]
        else:
            _, v, e = st
            t = v[1:]
            r = [(v[0], ('I', v2, e)) for v2 in self.byprefix.get(t, ())]
            if e[:self.K - 1] == t:
                r.append((v[0], ('E', e)))
        self.cache[st] = r
        return r

    def push(self, x, st):
        K, L = self.K, self.L
        if st[0] == 'E':
            r = st[1]
            n = (x,) + r if (r or x == 1) else ()
            if len(n) <= L:
                return ('E', n)
            v, e = n[:K], r
        else:
            v, e = (x,) + st[1][:K - 1], st[2]
        if v not in self.windows:
            self.need.add(v)
            return None
        return ('I', v, e)

    def rebuild(self):
        self.cache, self.byprefix, self.need = {}, {}, set()
        for v in self.windows:
            self.byprefix.setdefault(v[:self.K - 1], []).append(v)

    def grow(self):
        new = self.need - self.windows
        self.windows |= new
        return bool(new)


def search(machine, K, LL, LR, limit=10 ** 7, max_rounds=1000):
    T = parse(machine)
    left, right = Side(K, LL), Side(K, LR)
    start = (0, ('E', ()), ('E', ()))
    seen = {start}
    for rnd in range(max_rounds):
        left.rebuild()
        right.rebuild()
        todo, halts = deque(seen), set()
        while todo:
            c = todo.popleft()
            q, l, r = c
            for x, r2 in right.pops(r):
                t = T[q][x]
                if t is None:
                    halts.add(c)
                    continue
                w, d, q2 = t
                outs = []
                if d == 1:
                    l2 = left.push(w, l)
                    if l2 is not None:
                        outs.append((q2, l2, r2))
                else:
                    p1 = right.push(w, r2)
                    if p1 is None:
                        continue
                    for y, l2 in left.pops(l):
                        p0 = right.push(y, p1)
                        if p0 is not None:
                            outs.append((q2, l2, p0))
                for n in outs:
                    if n not in seen:
                        seen.add(n)
                        todo.append(n)
            if len(seen) > limit:
                print(f"stopped: more than {limit} abstract configurations", file=sys.stderr)
                return seen, halts, False
        grew = left.grow() | right.grow()
        print(f"round {rnd}: {len(seen)} abstract configurations, windows {len(left.windows)}/{len(right.windows)}, "
              f"halting {len(halts)}", file=sys.stderr, flush=True)
        if not grew:
            return seen, halts, True
    return seen, halts, False


def show(st):
    if st[0] == 'E':
        return ''.join(map(str, st[1])) + '#'
    return ''.join(map(str, st[1])) + '…' + ''.join(map(str, st[2])) + '#'


def main(argv):
    machine = argv[0]
    K, LL, LR = map(int, argv[1:4])
    limit = int(argv[4]) if len(argv) > 4 else 10 ** 7
    seen, halts, closed = search(machine, K, LL, LR, limit)
    print(f"{'closed' if closed else 'not closed'}: {len(seen)} abstract configurations, {len(halts)} can halt")
    for q, l, r in sorted(halts, key=str)[:20]:
        print(f"  {'ABCDEF'[q]}  left {show(l)}  right {show(r)}")


if __name__ == '__main__':
    main(sys.argv[1:])
