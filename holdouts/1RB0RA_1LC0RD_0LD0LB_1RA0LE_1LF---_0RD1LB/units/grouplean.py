#!/usr/bin/env python3
"""Every form that two pieces of the row can take when they run into each other; writes the table of lean/Groups.lean.

A tape is cut where two equal cells meet.  Between two cuts the cells alternate, so a group of pieces is a list of
lengths.  A length of 12 or more is only known mod 4 (12 to 15 stand for all of them), so finitely many forms remain.
`step` moves the head on such lists: it crosses a whole alternating stretch at once, or makes one step of the machine.
lean/Groups.lean has the same function and proves that it is right; here it only finds the forms.

A form is (side of the head, bit, lengths): the bit is the cell next to the group after the head has crossed the free
cells in front of it, and the lengths are read from the side of the head.

usage: python3 grouplean.py [../lean/Groups.lean]
"""
import itertools
import sys
import textwrap

BIG, WIN = 12, 12
TM = {}
for s, w in zip('ABCDEF', '1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB'.split('_')):
    for r in (0, 1):
        t = w[3 * r:3 * r + 3]
        TM[s, r] = None if t == '---' else (int(t[0]), t[1], t[2])


def bit(p): return 1 - p % 2
def st(p): return 'AABD'[p % 4]
def lst(b): return 'C' if b else 'B'


def pop(side):
    b, l = side
    (c, g), rest = l[0], l[1:]
    if c == 1:
        assert not g, 'a long stretch is used up'
        return b, rest
    return 1 - b, ((c - 1, g),) + rest


def push(side, first, new, run):
    """`run` cells, the first one pushed is `first`, the last one `new`."""
    b, l = side
    if l and first != b:
        (c, g), rest = l[0], l[1:]
        return new, ((c + run[0], g or run[1]),) + rest
    return new, (run,) + l


def after(b, c):                                    # the first cell beyond a stretch of c cells that begins with b
    return b if c % 2 else 1 - b


def step(right, s, left, rest):
    if right:
        b, l = rest
        if s == 'A' or (s == 'B' and b) or (s == 'D' and not b):
            p = {'A': 1 - b, 'B': 2, 'D': 3}[s]
            c = l[0][0]
            return True, st(p + c), push(left, 1 - b, bit(p + c), l[0]), (after(b, c), l[1:])
        w, d, s2 = TM[s, b]
        if d == 'R':
            return True, s2, push(left, w, w, (1, False)), pop(rest)
        return False, s2, left, push(pop(rest), w, w, (1, False))
    b, l = left
    if (s == 'C' and b) or (s == 'B' and not b):
        c = l[0][0]
        n = b ^ (c % 2)
        return False, lst(n), (after(b, c), l[1:]), push(rest, 1 - b, n, l[0])
    w, d, s2 = TM[s, b]
    if d == 'R':
        return True, s2, push(pop(left), w, w, (1, False)), rest
    return False, s2, pop(left), push(rest, w, w, (1, False))


def run(right, s, left, rest):
    n = 0
    while (rest if right else left)[1]:
        right, s, left, rest = step(right, s, left, rest)
        n += 1
        assert n < 400
    return right, s, left, rest, n


def norm(c): return c if c < BIG + 4 else BIG + c % 4
def forms_of(x):
    c, g = x
    return [norm(c + 4 * k) for k in (0, 1, 2, 3)] if g else [norm(c)]


def out(r):
    """The forms after a run, seen from the side where the head left; [] when the group is gone."""
    right, s, left, rest, n = r
    b, l = left if right else rest                  # from the side of the head
    if len(l) == 1:
        return [], None
    near, body, far = l[0], l[1:-1], l[-1]
    # bit next to the group as it lies now, then as the head will see it after crossing
    e = b ^ (1 - near[0] % 2)
    return [(right, 1 - e, f) for f in itertools.product(*map(forms_of, body))], (near[0], far[0])


def visits(form):
    right, g, ds = form
    body = tuple((d, d >= BIG) for d in ds)
    win = ((WIN, False),)
    if right:
        yield run(False, lst(g), (1 - g, body + win), (g, win))
    else:
        for q in range(4):
            if bit(q) == g:
                yield run(True, st(q), (g, win), (1 - g, body + win))


def cut(w):
    k = [i for i in range(len(w) - 1) if w[i] == w[i + 1]]
    return False, 1 - int(w[k[0]]), tuple(k[i + 1] - k[i] for i in range(len(k) - 1))


def closure(start):
    seen, todo, most, moves = {}, list(start), 0, []
    for x in todo: seen[x] = None
    while todo:
        x = todo.pop()
        seen[x] = []
        for r in visits(x):
            fs, m = out(r)
            most = max(most, r[4])
            if m: moves.append(m)
            for f in fs:
                if f not in seen:
                    seen[f] = None
                    todo.append(f)
                if x[0] and f[0]: seen[x].append(f)
    return seen, most, moves


def join(x, gap, y):
    """`gap` = length of the stretch between the last cut of x and the first cut of y."""
    b = 1 - x[1]                                    # last cell of x's own cells
    for d in x[2]: b = after(b, d)
    # b is the cell just after the last cut; the stretch begins with it
    e = b if gap % 2 else 1 - b
    return (False, x[1], x[2] + (gap,) + y[2]) if e == 1 - y[1] else None


UNITS = [cut('111' + '01' * m + z) for m in range(9) for z in ('00', '0000')]
SHOTS = [cut('111'), cut('000')]
LONE = [cut('00'), cut('11'), cut('0000')]


def rank(forms):
    r = {}

    def go(x):
        if x not in r:
            r[x] = None
            r[x] = 1 + max([go(y) for y in forms[x]], default=0)
        assert r[x] is not None, 'two groups can go on for ever'
        return r[x]
    for x in forms: go(x) if x[0] else r.setdefault(x, 1)
    return r


if __name__ == '__main__':
    small = lambda l: {(a[0], a[1], tuple(map(norm, a[2]))) for a in l}
    one, _, _ = closure(small(UNITS + SHOTS))
    normal = [x for x in one if not x[0]]
    one2, _, _ = closure(small(UNITS))
    units = [x for x in one2 if not x[0]]
    start = {(a[0], a[1], tuple(map(norm, a[2]))) for a in normal + LONE}
    for A, B in ((normal, normal), (LONE, units), (units, LONE)):
        for a in A:
            for b in B:
                for g in range(12, 16):
                    j = join(a, g, b)
                    if j: start.add((j[0], j[1], tuple(map(norm, j[2]))))
    forms, most, moves = closure(start)
    r = rank(forms)
    print(len(normal), 'single forms,', len(start), 'pairs to begin with,', len(forms), 'forms in all, at most', most, 'moves for one visit')
    print('free cells near', min(m[0] for m in moves), max(m[0] for m in moves), 'far', min(m[1] for m in moves), max(m[1] for m in moves), 'ways right at most', max(r.values()))
    if len(sys.argv) > 1:
        def enc(x):
            k = 1 + x[1] + 2 * x[0]
            for d in reversed(x[2]): k = 16 * k + d
            return k
        table = sorted((enc(x), r[x]) for x in forms)

        def tree(a, b):
            if a == b: return '.nil'
            m = (a + b) // 2
            return '(.node %s %d %d %s)' % (tree(a, m), *table[m], tree(m + 1, b))
        # cut the tree into parts, so that no definition is too deep and no check too long
        defs, proofs, step = [], [], 64

        def parts(a, b):
            if b - a <= step:
                n = len(defs)
                defs.append('def forms%d : Tab := %s' % (n, tree(a, b)[1:-1]))
                proofs.append('theorem ok%d : forms%d.all (formOk forms) = true := by decide +kernel' % (n, n))
                return n
            m = (a + b) // 2
            x, y = parts(a, m), parts(m + 1, b)
            n = len(defs)
            defs.append('def forms%d : Tab := .node forms%d %d %d forms%d' % (n, x, *table[m], y))
            proofs.append('theorem ok%d : forms%d.all (formOk forms) = true := all_node ok%d ok%d (by decide +kernel)' % (n, n, x, y))
            return n
        top = parts(0, len(table))
        defs.append('/-- The %d forms. -/\ndef forms : Tab := forms%d' % (len(table), top))
        defs += proofs + ['theorem all_forms : forms.all (formOk forms) = true := ok%d' % top]
        text = '\n'.join('\n'.join(textwrap.wrap(p, 116, subsequent_indent='  ', break_long_words=False)) for d in defs for p in d.split('\n')) + '\n'
        s = open(sys.argv[1]).read()
        b, e = '-- generated by units/grouplean.py: begin\n', '-- generated by units/grouplean.py: end'
        i, j = s.index(b) + len(b), s.index(e)
        open(sys.argv[1], 'w').write(s[:i] + text + s[j:])
