"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF as a chain of units that pass letters to the left.

This is the sweep rule (sweep_rule.py) sorted by unit instead of by sweep.  A unit of size u is 0 or 2 mod 3, reads
letters P Q R T from the unit on its right, and sends letters to the unit on its left:
    u = 0 mod 3:   P -> Q            Q -> P             R -> P, u - 1
    u = 2 mod 3:   P -> P R, u - 2   Q -> R, u + 1      T -> P, u + w - 2 (w: the unit that vanished on its right)
    u = 2 and P:   -> P R T; the unit and its right neighbour w vanish into the left neighbour, which from then on
                   reads what w read
The long unit x at the right end loses 3 per round and sends R P.  The left end reads P and Q and writes new units:
    9: P -> new 3, go to 17;  Q -> 19        19: P -> new 12, go to 9       17: P -> 27
    27: P -> new 12, go to 17;  Q -> 37      37: P -> new 21, go to 9
Q at 19, 17 or 37 would break the alternation of 3 and 21.  It never happens if the letters come in pairs PQ or QP.

    python3 unit_chain.py [ROUNDS]     compares every round of a run of the sweep rule with the chain, then runs
                                       the chain freely (default 1500 rounds)
"""
import sys
from sweep_rule import machine, sweep

sys.setrecursionlimit(100000)
LEFT_END = {('9', 'P'): (3, '17'), ('9', 'Q'): (0, '19'), ('19', 'P'): (12, '9'), ('17', 'P'): (0, '27'),
            ('27', 'P'): (12, '17'), ('27', 'Q'): (0, '37'), ('37', 'P'): (21, '9')}


class Unit:
    def __init__(self, u, right):
        self.u, self.right, self.left = u, right, None


class Chain:
    def __init__(self, units, end=None):
        """units from right to left; end: state of the left end, or None to drop what arrives there."""
        self.end, self.born = end, []
        self.x = self.last = Unit(units[0], None)
        for u in units[1:]:
            self.add(u)

    def add(self, u):
        self.last.left = Unit(u, self.last)
        self.last = self.last.left

    def send(self, n, z):
        if n is None:
            if self.end:
                new, self.end = LEFT_END[self.end, z]       # KeyError: a case that breaks the alternation
                if new:
                    self.born.append(new)
                    self.add(new)
            return
        r = n.u % 3
        if r == 0 and z in 'PQ':
            self.send(n.left, 'Q' if z == 'P' else 'P')
        elif r == 0 and z == 'R':
            n.u -= 1
            self.send(n.left, 'P')
        elif r == 2 and z == 'Q':
            n.u += 1
            self.send(n.left, 'R')
        elif r == 2 and z == 'T':
            self.send(n.left, 'P')
        elif r == 2 and z == 'P' and n.u > 2:
            n.u -= 2
            self.send(n.left, 'P')
            self.send(n.left, 'R')
        elif r == 2 and z == 'P':
            for c in 'PRT':
                self.send(n.left, c)
            v, w = n.left, n.right
            v.u += w.u - 2
            v.right = w.right
            if w is self.x:
                self.x = v
            else:
                w.right.left = v
        else:
            raise ValueError((n.u, z))

    def round(self):
        assert self.x.u % 3 == 0 and self.x.u > 3
        self.x.u -= 3
        self.send(self.x.left, 'R')
        self.send(self.x.left, 'P')

    def units(self):
        out, n = [], self.x
        while n:
            out.append(n.u)
            n = n.left
        return out


def snapshots(sweeps):
    """Units from right to left, without the last 15, at every visit to the right end; and the left-end distance."""
    s = next((lo, a) for n, lo, a in machine(10 ** 6) if n > 20000)
    for _ in range(sweeps):
        a = s[1]
        if all(k == '|' for _, k in a[:-1]):
            yield [(q[0] - p[0] - 1) // 2 for p, q in zip(a, a[1:])][::-1][1:], a[0][0] - s[0]
        s = sweep(*s)


if __name__ == '__main__':
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    snap = list(snapshots(6000))
    good = 0
    for (a, _), (b, _) in zip(snap[20:], snap[21:]):
        c = Chain(a)
        c.round()
        w = c.units()
        k = min(len(w), len(b)) - 1
        good += w[:k] == b[:k]
    print(f'single rounds that agree with the sweep rule: {good} of {len(snap) - 21}')
    assert snap[20][1] == 9
    c = Chain(snap[20][0], '9')
    for i in range(20, len(snap) - 1):
        c.round()
    a, b = c.units(), snap[-1][0]
    print(f'free run over {len(snap) - 21} rounds: all {len(b)} units agree:', a == b)
    low = c.x.u
    for _ in range(rounds):
        c.round()
        low = min(low, c.x.u)
    odd = [u for u in c.born if u != 12]
    print(f'{rounds} more rounds: {len(c.born)} units written, x = {c.x.u} (lowest {low}),',
          '3 and 21 alternate:', all(p != q for p, q in zip(odd, odd[1:])))
