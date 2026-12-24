"""One sweep of 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF as a finite rule on unit boundaries.

Between two sweeps the tape is described by the left end `lo` and a list of marks (position,
kind), left to right.  '|' is a boundary between two units, 'S' and 'T' are places where a right
sweep stops (state A on a 1, state D on a 0).  The last mark is always the 'T' at the right end.
The head goes right to the leftmost S or T, then back to the left end, and moves each mark it
passes by an amount given by a finite automaton whose input is the distance to the next mark
mod 6 (tables NEXT and MOVE).  Marks to the right of the stop do not change.

    python3 sweep_rule.py [steps]      run the rule freely from an early tape, and compare it with
                                       the machine after every sweep
    python3 sweep_rule.py --far N      run the rule alone for N sweeps; it stops if a case that has
                                       no rule comes up
"""
import re
import sys
from collections import defaultdict

M = "1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF"
T = {}
for i, s in enumerate(M.split('_')):
    for b in (0, 1):
        x = s[3 * b:3 * b + 3]
        T['ABCDEF'[i], b] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, x[2])

# state after the next mark on the way left, from the old distance mod 6
NEXT = {('P', 1): 'Q', ('P', 5): 'P', ('Q', 1): 'P', ('Q', 5): 'R', ('R', 1): 'P', ('F', 1): 'R',
        ('S', 2): 'R', ('S', 4): 'P', ('T', 5): 'P', ('T', 0): 'Q', ('END', 1): 'F'}
MOVE = {'Q': (6, '|'), 'R': (4, '|'), 'F': (1, 'S')}
# left end: how far it moves, from the state and the distance mod 6 of the last mark to `lo`
LEFT = {('P', 1): -4, ('P', 3): -5, ('P', 5): -2, ('Q', 1): -2, ('Q', 3): -4, ('Q', 5): -5,
        ('R', 3): -4, ('S', 2): -5, ('S', 4): -2}


class NoRule(Exception):
    pass


def sweep(lo, a):
    """One sweep. a: marks from left to right.  Returns the new (lo, a)."""
    i = next(j for j, m in enumerate(a) if m[1] != '|')
    x, kind = a[i]
    right = a[i + 1:]
    new = []                      # marks from right to left
    if kind == 'S' and right and right[0][0] - x < 5:
        raise NoRule('S', right[0][0] - x)
    if kind == 'S' and i and x - a[i - 1][0] == 2:       # an empty unit in front of the stop
        new += [(x + 4, 'S'), (x + 3, 'S'), (x + 2, 'T')]
        z, y, i = 'R', x - 2, i - 1
    elif kind == 'S':
        new += [(x + 3, '|')]
        z, y = 'S', x
    elif right:                   # T S S: all three marks vanish
        if right[:2] != [(x + 1, 'S'), (x + 2, 'S')] or right[2][1] == 'T':
            raise NoRule('T', [(p - x, k) for p, k in right[:3]])
        right = right[2:]
        z, y = 'T', x
    else:
        new += [(x + 4, 'T')]
        z, y = 'END', x
    for j in range(i - 1, -1, -1):
        x = a[j][0]
        z2 = NEXT.get((z, (y - x) % 6))
        if z2 is None:
            raise NoRule(z, y - x)
        if z2 == 'P':
            m = (6, '|') if j and (x - a[j - 1][0]) % 6 == 1 else (3, 'S')
        else:
            m = MOVE[z2]
        new.append((x + m[0], m[1]))
        z, y = z2, x
    d = LEFT.get((z, (y - lo) % 6))
    if d is None:
        raise NoRule('left end', z, y - lo)
    if d == -5:
        new.append((lo + d + 9, '|'))
    return lo + d, new[::-1] + right


def machine_state(steps):
    """Yields (step, tape, head, state, lo, hi) at every arrival at the left end after a sweep."""
    t = defaultdict(int)
    p = lo = hi = top = start = 0
    q, due = 'A', False
    for n in range(steps):
        t[p], d, q = T[q, t[p]]
        p += d
        hi = max(hi, p)
        top = max(top, p)
        if p < lo:
            due = due or top - p > 16
            lo = top = p
            start = n
        elif due and p == lo + 14:
            due = False
            yield start, t, p, q, lo, hi


def decode(t, p, q, lo, hi):
    """The marks: read on to the right from the head, passing over the places where it would stop."""
    v = ''.join(str(t[k]) for k in range(lo, p))
    for k in range(p, hi + 4):
        if (q, t[k]) == ('A', 1):
            v += 'S'
        elif (q, t[k]) == ('D', 0):
            v, q = v + 'T', 'A'
        else:
            v, q = v + str(T[q, t[k]][0]), T[q, t[k]][2]
    return [(lo + m.start(), '|' if m.group() == '00' else m.group()) for m in re.finditer('00|S|T', v)]


def machine(steps):
    """Yields (step, lo, marks) at every arrival at the left end after a sweep."""
    for n, t, p, q, lo, hi in machine_state(steps):
        yield n, lo, decode(t, p, q, lo, hi)


def check(steps, first):
    state, count, size = None, 0, 0
    for n, lo, a in machine(steps):
        if state is None:
            if n >= first:
                state, n0 = (lo, a), n
            continue
        state = sweep(*state)
        assert state == (lo, a), (n, state, (lo, a))
        count, size = count + 1, len(a)
    print(f'{count} sweeps from step {n0} to step {n}: rule and machine agree on every mark;'
          f' {size} marks at the end')


def far(count, first):
    state = next((lo, a) for n, lo, a in machine(10 ** 6) if n >= first)
    for k in range(count):
        state = sweep(*state)
    lo, a = state
    print(f'{count} sweeps with a rule for every case; {len(a)} marks, tape {a[-1][0] - lo} wide')
    print('last units', [(q[0] - p[0] - 1) // 2 for p, q in zip(a[-14:], a[-13:])])


if __name__ == '__main__':
    if sys.argv[1:2] == ['--far']:
        far(int(sys.argv[2]), 20000)
    else:
        check(int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6, 20000)
