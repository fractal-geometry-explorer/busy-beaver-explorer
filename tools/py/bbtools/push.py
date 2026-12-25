"""The two-word sweepers as one map on the side of the tape behind the head (tools/lean/TM/Push.lean).

One round of the run puts `10` in front of the word next to the head and visits it once.  A visit starts in state D on
the 0 next to the word and ends when the head leaves that 0 to the other side.  Here a visit is run cell by cell, with a
visit to what lies behind a 0 read in D as one move, and with many visits at once to the usual words:

- digits 010, 110, 100 (0, 1, 2): a base-3 counter with the lowest digit first, passing its carries on;
- 1010: passes on two visits for each one.

This is exact for the tables below: there every visit ends in state E (or in F, where F0 = E0 and the cell behind is 0).

usage: python3 -m bbtools.push run MACHINE ROUNDS     4000 rounds: about a minute
       python3 -m bbtools.push check                  all tables: visits to 20,000 random words, and the first rounds, cell by cell
"""
import random
import sys

# machine: mirrored?, the states that play the parts A, B, C, D, E of tools/lean/TM/Push.lean, steps to the start, word
TABLES = {
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---': (False, 'ABCDE', 8, '1'),
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---': (False, 'ABCDE', 8, '1'),
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---': (False, 'ABCDE', 8, '1'),
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---': (False, 'ABCDE', 8, '1'),
    '1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---': (True, 'CABED', 13, '1'),
    '1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA': (True, 'DBCFE', 27, '1101'),
    '1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---': (True, 'CABED', 13, '1'),
}
CELLS = ('010', '110', '100')
DIGIT = {c: d for d, c in enumerate(CELLS)}


class Halt(Exception):
    pass


class Machine:
    def __init__(self, name):
        mirror, parts, self.steps, self.word = TABLES[name]
        self.rule = {}
        for q, row in enumerate(name.split('_')):
            for b in (0, 1):
                w = row[3 * b:3 * b + 3]
                self.rule[q, b] = None if w == '---' else (w[0], 1 if (w[1] == 'R') != mirror else -1, ord(w[2]) - 65)
        self.a, _, self.c, self.d, self.e = (ord(p) - 65 for p in parts)
        self.most = 0       # the most visits made at once to one place: at least that many steps
        self.out = {q for q in range(6) if self.rule[q, 0] == self.rule[self.e, 0]}      # these read a 0 like E

    def one(self, y, raw=False):
        """One visit to y, a 0 in front of blank tape added as needed: what is left, without the 0 next to it."""
        left, i, right, q, first = [], 0, ['0'], self.d, True
        while right:
            a = right.pop()
            if a == '0' and q == self.d and not first and not raw:
                y, left, i, q = self.visits(''.join(reversed(left)) + y[i:], 1), ['0'], 0, self.e
                continue
            first = False
            r = self.rule[q, int(a)]
            if r is None:
                raise Halt
            w, d, q = r
            if d == 1:
                left.append(w)
                continue
            right.append(w)
            if left:
                right.append(left.pop())
            else:
                right.append(y[i] if i < len(y) else '0')
                i += 1
        assert left.pop() == '0'
        if q not in self.out:
            raise ValueError('a visit ends in state ' + 'ABCDEF'[q])
        return (''.join(reversed(left)) + y[i:]).rstrip('0')

    def visits(self, y, n):
        out = []
        while n:
            if len(y) < 40 or '1' not in y[-40:]:
                y += '0' * 60
            i, m = 0, len(y) - 8
            while n and i < m:
                if y.startswith('1010', i):
                    out.append('1010')
                    i, n = i + 4, 2 * n
                    self.most = max(self.most, n)
                elif y[i:i + 3] in DIGIT:
                    n, x = divmod(n + DIGIT[y[i:i + 3]], 3)
                    out.append(CELLS[x])
                    i += 3
                else:
                    break
            y = y[i:]
            if n and i < m:
                y = self.one(y)
                n -= 1
                if n and out:       # what was passed over is not touched by the visits that are left
                    continue
        return (''.join(out) + y).rstrip('0')


def run(name, rounds):
    m = Machine(name)
    y = m.word
    for k in range(1, rounds + 1):
        y = m.visits('10' + y, 1)
        if k % 1000 == 0 or k == rounds:
            print('%s: %d rounds, no halt; word of %d cells; more than 10^%d steps'
                  % (name, k, len(y), int((m.most.bit_length() - 1) * 0.30102)), flush=True)


def check():
    for name in TABLES:
        m, n, halts = Machine(name), 0, 0
        random.seed(1)
        for _ in range(20000):
            y = ''.join(random.choice(('0', '1', '10', '010', '110', '100', '1010')) for _ in range(random.randint(1, 7)))
            y = '10' + y + '1'
            got = []
            for raw in (False, True):
                try:
                    got.append(m.one(y, True) if raw else m.visits(y, 1))
                except Halt:
                    got.append('halt')
            assert got[0] == got[1], (name, y, got)
            n, halts = n + 1, halts + (got[0] == 'halt')
        t, p, q, y, k = {}, 0, 0, m.word, -1
        for s in range(300000):
            if s >= m.steps and q == m.a and not t.get(p) and not t.get(p - 1) and t.get(p + 1) == '1' \
                    and all(v == '0' for x, v in t.items() if x > p + 1):
                k += 1
                if k:
                    y = m.visits('10' + y, 1)
                assert y == ''.join(t.get(x) or '0' for x in range(p - 2, min(t) - 1, -1)).rstrip('0'), (name, k)
            w, d, q = m.rule[q, int(t.get(p) or 0)]
            t[p] = w if w == '1' else None
            p += d
        print('%s: %d words (%d halt), the first %d rounds: as cell by cell' % (name, n, halts, k))


if __name__ == '__main__':
    sys.setrecursionlimit(10 ** 6)
    if sys.argv[1] == 'check':
        check()
    else:
        run(sys.argv[2], int(sys.argv[3]))
