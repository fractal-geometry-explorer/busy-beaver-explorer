"""The outermost events of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---: how long does the extra cell of a rare event last?

Mirrored table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC--- from blank tape.  Three things are done in one go:

- a visit in D to the left side, by the rules of the README (`visits`); the events inside it are not listed.  Such a visit
  never halts while the left side is in stagerun/mleft_closed.aut (tested, not proved);
- all events at one cell up to the first that sends a carry out of the chain on the right, by the ported chain law
  (`cap`, `add`);
- everything else is run cell by cell.

So this follows the machine exactly if the rules and the law are ported correctly; `check` compares the rare events with
a run cell by cell.  Printed for each rare event (Z empty, Q = 1^w, 0 1^k or 1 0 1^k, then `01 00`): the type (A: the
right side is 011000101 and then blank; B: 01101001000101100010001000100010001011000101; x: another), its kind, the
cell, whether the left side has an extra cell, the visits to the left side since the rare event before, the number of
those after which the last extra cell was gone, and the left side (digits 0 1 2, s = 1010).

usage: python3 py/mtop.py run ROUNDS      stops after ROUNDS rare events of type A (150: about a minute)
       python3 py/mtop.py check STEPS     (20000000: about a minute)
"""
import collections
import re
import sys

W = (1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, None)
D = (1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 0)
Q = (1, 4, 2, 4, 0, 3, 0, 1, 2, 5, 2, 0)
DIGIT = {'010': 0, '110': 1, '100': 2}
CELLS = ('010', '110', '100')
RARE = re.compile('011(?:(01010001)|(0001))?(?:0101)*0100')
LAYOUT = re.compile('0(?:[01]010)*11(?:0[01]01)*?01')
TYPE = {'011000101': 'A', '01101001000101100010001000100010001011000101': 'B'}
N = 1 << 18


# ---- the left side: a string read away from the event cell, blank behind it, without the 0 it starts with ----

def visit(y):
    """One visit: (what is left behind, number of visits to the rest, the rest)."""
    if y[0] == '0':
        return '1', 0, y[1:]
    if y[1] == '1':
        return '10', 0, y[2:]
    z, y = '', y[2:]
    while y.startswith('110'):      # a visit to the rest first, and what it leaves is read on
        z, y = z + '010', visits(y[3:], 1) + '0000'
    if y[0] == '0':
        return z + '010', 1, y[1:]
    if y[1] == '0':
        return z + '1010', 2, y[2:]
    if y[3] == '1':
        raise SystemExit('HALT in a visit to the left side')
    return z + '010110', 1, y[4:]


def visits(y, n):
    """n visits: digits are a base-3 number, a separator passes on twice what it gets, anything else by `visit`."""
    out = []
    while n:
        if len(y) < 40 or '1' not in y[-40:]:
            y += '0' * 60
        if y.startswith('1010'):
            out.append('1010')
            y, n = y[4:], 2 * n
            continue
        d = []
        while y[3 * len(d):3 * len(d) + 3] in DIGIT:
            d.append(DIGIT[y[3 * len(d):3 * len(d) + 3]])
        if d:
            y = y[3 * len(d):]
            for x in d:
                n, x = divmod(n + x, 3)
                out.append(CELLS[x])
            continue
        a, k, r = visit(y)
        y = a + visits(r, k)
        n -= 1
    return (''.join(out) + y).rstrip('0')


def units(y):
    """The left side in digits and separators; `[...]` from an extra cell on."""
    y = y.rstrip('0')
    o = ''
    while y:
        if y == '1' or (y + '00')[:3] in DIGIT:
            o += str(DIGIT[(y + '00')[:3]])
            y = y[3:]
        elif (y + '0')[:4] == '1010':
            o += 's'
            y = y[4:]
        else:
            return o + '[' + y + ']'
    return o


def plain(y):
    return '[' not in units(y)


def life(y, n):
    """The number of visits, up to n, after which no extra cell is left (n if there is one to the end)."""
    lo, hi = 0, 1
    while hi < n and not plain(visits(y, hi)):
        lo, hi = hi, 2 * hi
    hi = min(hi, n)
    while hi - lo > 1:
        c = (lo + hi) // 2
        lo, hi = (lo, c) if plain(visits(y, c)) else (c, hi)
    return hi


# ---- the right side: Z (11 Q 01 P 10)* 11 Q 01 R, as one counter whose words pass on 3 for each wrap ----

def words(x):
    """The positions of the digits of each word of the chain in x (the cells behind the event cell)."""
    ws, j = [], 0

    def word(a, b, at):
        nonlocal j
        w = []
        while x[j:j + 4] in (a, b):
            w.append(j + at)
            j += 4
        ws.append(w)
    word('0010', '1010', 0)
    while x[j:j + 2] == '11':
        j += 2
        word('0001', '0101', 1)
        if x[j:j + 2] != '01':
            return ws[:len(ws) // 2 * 2 - 1]
        j += 2
        word('1000', '1010', 2)
        if x[j:j + 4] != '1011':
            break
        j += 2
    return ws


def cap(t, p, ws):
    """The number of events for which no carry leaves the chain."""
    room = 0
    for i, w in enumerate(reversed(ws)):
        v = sum(t[p + j] << k for k, j in enumerate(w))
        room = ((room // 3 + 1 if i else 1) << len(w)) - 1 - v
    return room


def add(t, p, ws, n):
    for w in ws:
        v = sum(t[p + j] << k for k, j in enumerate(w)) + n
        for k, j in enumerate(w):
            t[p + j] = v >> k & 1
        n = 3 * (v >> len(w))


class Run:
    def __init__(self):
        self.t, self.p, self.q, self.lo, self.hi = bytearray(N), N // 2, 1, N // 2, N // 2

    def text(self, a, b):
        return self.t[a:b].translate(bytes([48, 49]) + bytes(254)).decode()

    def left(self, p):
        return self.text(self.lo - 2, p)[::-1].rstrip('0')

    def right(self, p):
        return self.text(p, self.hi + 40)

    def set_left(self, p, y):
        self.t[self.lo - 2:p] = bytes(p - self.lo + 2)
        self.lo = min(self.lo, p - len(y))
        self.t[p - len(y):p] = bytes(map(int, reversed(y)))

    def step(self):
        i = 2 * self.q + self.t[self.p]
        if W[i] is None:
            raise SystemExit('HALT')
        self.t[self.p] = W[i]
        self.p += D[i]
        self.q = Q[i]
        self.lo, self.hi = min(self.lo, self.p), max(self.hi, self.p)

    def event(self):
        """The right side if the head is at an event."""
        t, p = self.t, self.p
        if self.q == 0 and not t[p] and not t[p - 1]:
            x = self.right(p)
            return x if LAYOUT.match(x) else None


def rare_events():
    """The outermost rare events: (cell, kind, left, right, visits since the one before, life of the extra cell)."""
    r, e, n, alive = Run(), None, 0, 0
    while True:
        r.step()
        if r.q == 3 and r.p == (e or 0) - 1 and not r.t[r.p]:
            r.set_left(r.p, visits(r.left(r.p), 1))
            r.p, r.q = r.p + 1, 5
            continue
        x = r.event()
        if not x:
            continue
        e = r.p
        y = r.left(e - 1)
        ws = words(x[1:])
        j = cap(r.t, e + 1, ws) if len(ws) > 1 else 0
        if j:
            if not plain(y):
                alive = n + life(y, j)
            y = visits(y, j)
            r.set_left(e - 1, y)
            add(r.t, e + 1, ws, j)
            x = r.right(e)
        n += j or 1
        if not j and not plain(y):
            alive = n
        m = RARE.match(x)
        if m:
            yield e - N // 2, 3 if m.group(1) else 2 if m.group(2) else 1, y, x.rstrip('0'), n, alive
            n = alive = 0


def short(n):
    return str(n) if n < 10 ** 6 else '10^%d' % (len(str(n)) - 1)


def run(rounds):
    a, count, lives, bad = 0, collections.Counter(), collections.defaultdict(collections.Counter), 0
    for cell, kind, y, x, n, alive in rare_events():
        ty = TYPE.get(x, 'x')
        a += ty == 'A'
        u = units(y)
        bad += '[' in u
        count[ty] += 1
        lives[ty][short(alive)] += 1
        u = re.sub('s{4,}', lambda m: ' s^%d ' % len(m.group()), u).strip()
        print('%4d %s kind %d cell %5d  %s  visits %7s  extra cell gone after %3s  %s'
              % (a, ty, kind, cell, 'EXTRA CELL' if '[' in u else 'plain', short(n), short(alive), u[:60]))
        if a == rounds:
            break
    print('rare events by type %s; with an extra cell on the left: %d' % (dict(count), bad))
    for ty, c in sorted(lives.items()):
        print('  up to type %s the extra cell was gone after (visits: times) %s' % (ty, dict(c.most_common())))


def check(steps):
    r, got = Run(), []
    for _ in range(steps):
        r.step()
        if r.q == 0 and r.t[r.p + 1] and r.t[r.p + 2] and not r.t[r.p]:
            x = r.event()
            if x and RARE.match(x):
                got.append((r.p - N // 2, r.left(r.p - 1), x.rstrip('0')))
    i = same = 0
    for cell, _, y, x, _, _ in rare_events():
        j = i
        while j < len(got) and got[j] != (cell, y, x):
            j += 1
        if j == len(got):
            break
        i = j + 1
        same += 1
    missed = [g for g in got[i:] if g[2] in TYPE]
    print('%d steps cell by cell: %d rare events, among them in order the first %d of this script; after those %d of type A or B'
          % (steps, len(got), same, len(missed)))


if __name__ == '__main__':
    sys.setrecursionlimit(10 ** 6)
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    {'run': run, 'check': check}[sys.argv[1]](int(sys.argv[2]))
