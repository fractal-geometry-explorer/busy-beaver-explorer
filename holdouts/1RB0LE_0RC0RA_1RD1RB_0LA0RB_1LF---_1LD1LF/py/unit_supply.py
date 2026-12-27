"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: what each r of the group chain (unit_groups.py) reads, and what that
means for the supply of the long unit.

An r sends an `a` on entering a group, then reads one letter there: on b it moves on, on a it sends b and moves on or
dies with the group (sending `a`), on the next r (R below, only at the first group) it sends b.  After n rounds in
which the r's have read A letters a and B letters b, the left end has received n + B letters a and n + A - B letters b.

    python3 unit_supply.py [ROUNDS]        (default 5000)
"""
import re
import sys
from collections import Counter
from unit_chain import snapshots
from unit_groups import Group, Groups, grouped, half


class Reads(Groups):
    """Groups, with the word read by each r in self.word.  Group.holds is the number of the r, or False."""
    def __init__(self, x, groups, end):
        self.word, self.out = [], []
        super().__init__(x, [], end)
        for b, d, holds in groups:
            self.add(Group(b, d, self.new() if holds else False))

    def new(self):
        self.word.append('')
        return len(self.word) - 1

    def round(self):
        self.x -= 1
        self.pass_on(self.first, self.new())

    def pass_on(self, g, z):
        """z: a letter 'a', 'b' or the number of an r."""
        while g:
            is_r, held = not isinstance(z, str), g.holds
            if held is False:
                if is_r:
                    g.holds, z = z, 'a'
                g = g.left
                continue
            self.word[held] += 'R' if is_r else z
            if z == 'b':
                g.holds, z, g = False, held, g.left
                continue
            assert g.right is None or not is_r
            self.pass_on(g.left, 'b')
            if g.b > 1:
                g.b -= 1
                g.holds, z, g = z if is_r else False, held, g.left
                continue
            self.remove(g)
            g, z = (self.first, z) if is_r else (g.left, 'a')
        self.out.append(z)
        self.left_end(z)


if __name__ == '__main__':
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    x, g, wait = grouped(half([u for u, _ in snapshots(6000)][20], '9'))
    c = Reads(x, g, ('a', 1, wait))
    p = Groups(x, g, ('a', 1, wait))
    for _ in range(rounds):
        c.round()
        p.round()
    print('same groups as unit_groups.py:', c.x == p.x and [(b, d) for b, d, _ in c.groups()]
          == [(b, d) for b, d, _ in p.groups()])
    w = c.word
    A, B = (sum(v.count(z) for v in w) for z in 'ab')
    E = sum('aa' == v[i:i + 2] for v in w for i in range(len(v)))
    late = w[len(g):]
    print('words read that are not R(ba|baa)* or its beginning:',
          sum(not re.fullmatch('R?(baa?)*b?', v) for v in late), '; commonest:', Counter(late).most_common(5))
    a, b = c.out.count('a'), c.out.count('b')
    print(f'n = {rounds}, A = {A}, B = {B}, aa read E = {E}')
    print(f'left end received a: {a} (n + B = {rounds + B}), b: {b} (n + A - B = {rounds + A - B})')
    print(f'aa per letter {(a - b) / (a + b):.3f}; needed 1/6; 5B - 7E = {(5 * B - 7 * E) / rounds:.2f} n, needed 2 n')
