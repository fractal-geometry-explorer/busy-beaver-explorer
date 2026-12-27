"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF as a chain of groups of two units, and the proof of the pairing.

Left of the long unit the units (unit_chain.py), taken from right to left, group in twos of sizes 3b, 3b + 9d with
b >= 1, d >= 0.  The letters between groups are a = PQ, b = QP, r = PR.  A group either holds an r or not:
    holds none:   a -> a             b -> b             r -> a, now holds it
    holds one:    b -> r             a -> b r, b - 1    r -> b r, b - 1, holds the new one   (r only next to x)
If b would become 0 the group vanishes instead: it sends b a (on a) or b (on r; that r goes to the next group), and
its d is added to the group on its right, or 3d to the long unit (counted in threes).
The long unit loses 1 per round and sends r.  At the left end a letter that differs from the one before writes a 12,
a letter that repeats it writes a 3 or a 21 in turn.

    python3 unit_groups.py [ROUNDS]
        1. closes the set of 4-letter words between groups, from the source r r r ...: no `bb`, no `aaa`
        2. compares every round with the unit chain, and a free run of 330 rounds
        3. runs the groups freely (default 1500 rounds)
"""
import sys
from collections import Counter, defaultdict
from unit_chain import Chain, snapshots

sys.setrecursionlimit(200000)


def words(k=4):
    """All k-letter words that can appear between groups (hit or vanish is left open at every hit)."""
    def step(s, z):
        if s == 'gone':
            return [(s, z)]
        if s == 'empty':
            return [('holds', 'a')] if z == 'r' else [(s, z)]
        if z == 'b':
            return [('empty', 'r')]
        return [('empty', 'br'), ('gone', 'ba')] if z == 'a' else [('holds', 'br'), ('gone', 'br')]
    found = {'r' * k}
    while True:
        succ = defaultdict(list)
        for g in found:
            succ[g[:-1]].append(g[-1])
        todo = [(n, 'empty', '') for n in succ]
        seen, new = set(todo), set()
        while todo:
            n, s, h = todo.pop()
            for z in succ[n]:
                for s2, out in step(s, z):
                    h2 = h
                    for c in out:
                        h2 += c
                        if len(h2) == k:
                            new.add(h2)
                            h2 = h2[1:]
                    q = n[1:] + z, s2, h2
                    if q not in seen:
                        seen.add(q)
                        todo.append(q)
        if new <= found:
            return found
        found |= new


class Group:
    def __init__(self, b, d, holds=False):
        self.b, self.d, self.holds, self.left, self.right = b, d, holds, None, None


class Groups:
    def __init__(self, x, groups, end):
        """x: long unit in threes.  end: (previous letter, size in threes of the next repeat, unit waiting for its
        partner or None), or None to drop what arrives at the left end."""
        self.x, self.end, self.first, self.last, self.gone = x, end, None, None, 0
        for g in groups:
            self.add(Group(*g))

    def add(self, g):
        if self.last:
            self.last.left, g.right = g, self.last
        else:
            self.first = g
        self.last = g

    def left_end(self, z):
        if self.end is None:
            return
        assert z != 'r', 'an r reaches the left end'
        prev, repeat, wait = self.end
        u = 4
        if z == prev:
            u, repeat = repeat, 8 - repeat
        if wait is None:
            wait = u
        else:
            assert u >= wait and (u - wait) % 3 == 0, 'a group that is not (3b, 3b + 9d)'
            self.add(Group(wait, (u - wait) // 3))
            wait = None
        self.end = z, repeat, wait

    def remove(self, g):
        self.gone += 1
        if g.right:
            g.right.d += g.d
            g.right.left = g.left
        else:
            self.x += 3 * g.d
            self.first = g.left
        if g.left:
            g.left.right = g.right
        else:
            self.last = g.right

    def send(self, g, z):
        if g is None:
            self.left_end(z)
        elif not g.holds:
            g.holds = z == 'r'
            self.send(g.left, 'a' if z == 'r' else z)
        elif z == 'b':
            g.holds = False
            self.send(g.left, 'r')
        else:
            assert z == 'a' or g.right is None, 'r r away from the long unit'
            self.send(g.left, 'b')
            if g.b > 1:
                g.b -= 1
                g.holds = z == 'r'
                self.send(g.left, 'r')
            elif z == 'a':
                assert g.right, 'a reaches the first group'
                self.send(g.left, 'a')
                self.remove(g)
            else:
                self.remove(g)
                self.send(self.first, 'r')

    def round(self):
        self.x -= 1
        self.send(self.first, 'r')

    def groups(self):
        out, g = [], self.first
        while g:
            out.append((g.b, g.d, g.holds))
            g = g.left
        return out


def grouped(c):
    """x, groups and waiting unit of a unit chain that has just read half a letter (R)."""
    x, *w = c.units()
    g = []
    for b, a in zip(w[::2], w[1::2]):
        holds = b % 3 == 2
        b += holds
        assert b % 3 == 0 and a >= b and (a - b) % 9 == 0
        g.append((b // 3, (a - b) // 9, holds))
    return x // 3, g, w[-1] // 3 if len(w) % 2 else None


def half(units, end=None):
    c = Chain(units, end)
    c.send(c.x.left, 'R')
    return c


if __name__ == '__main__':
    w = words()
    print(f'closed set of {len(w)} words of 4 letters;', 'bb occurs:', any('bb' in v for v in w),
          '; aaa occurs:', any('aaa' in v for v in w), '; without r:', sorted(v for v in w if 'r' not in v))
    snap = [u for u, _ in snapshots(6000)]
    state = [grouped(half(u)) for u in snap]
    good = 0
    for (x, g, _), (x2, g2, _) in zip(state[20:], state[21:]):
        c = Groups(x, g, None)
        c.round()
        h = c.groups()
        k = min(len(h), len(g2)) - 1
        good += c.x == x2 and h[:k] == g2[:k]
    print(f'{len(snap)} snapshots group in twos; rounds that agree with the unit chain: {good} of {len(snap) - 21}')
    u = half(snap[20], '9')
    x, g, wait = grouped(u)
    c = Groups(x, g, ('a', 1, wait))
    for _ in range(330):
        c.round()
        u.x.u -= 3
        u.send(u.x.left, 'P')
        u.send(u.x.left, 'R')
    print('free run over 330 rounds agrees on x and every group:', (c.x, c.groups(), c.end[2]) == grouped(u))
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    low, deep, gone, held = c.x, 0, c.gone, sum(h for _, _, h in c.groups())
    for k in range(rounds):
        c.round()
        low = min(low, c.x)
        if k % 10 == 0:
            deep = max([deep] + [i for i, (_, _, h) in enumerate(c.groups(), 1) if h])
    g = c.groups()
    print(f'{rounds} more rounds: x = {3 * c.x} (lowest {3 * low}), {len(g)} groups, an r is held at most {deep} groups'
          f' from the right (every 10th round); {c.gone - gone} groups vanished, r held {held} before, '
          f'{sum(h for _, _, h in g)} after')
    print('d of the groups:', dict(Counter(d for _, d, _ in g)))
