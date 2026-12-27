"""The weighted list of cases behind lean/BlockTable.lean: only whole runs over an untouched block and the pairs 00 between blocks cost anything.

This is gap_bound.py with three pairs instead of two in view left of the head, and with one more label: V = an untouched pair.  Untouched pairs
have no weight.  Instead, touching one costs 14 if it is a 00, 9 if it is a 10 and the head is in state C or D (then it runs through the whole block), and
nothing otherwise.  In each step the sum of the weights, the height of the case and the costs paid so far does not decrease.  A pair of the gap
weighs 1, and no pair right of the head weighs more than 0.

usage: block_count.py          checks the list and compares it with the Lean file (a few seconds)
       block_count.py lean     writes the lists into lean/BlockTable.lean
"""
import itertools
import pathlib
import re
import sys
from collections import defaultdict

from gap_bound import NAMES, left_label, right_label
from way_back import FROM_L, FROM_R

LEAN = pathlib.Path(__file__).resolve().parent.parent / 'lean' / 'BlockTable.lean'
FRESH = (20, 21)                  # pairs 00 and 10 with the label V = 5
NAMES = NAMES | {'0V': 20, '1V': 21}
WEIGHTS = {side: {(NAMES[w[:2]], NAMES[w[2:4]]): int(w[5:]) for w in text.split()} for side, text in {
    'left': '0Z0Z=1 1a0Z=1 3b0Z=-12 1N3b=-3 0R1N=-2 2R1N=-15 3R1N=-1 3R3b=-4 0R0R=-9 0R1R=-2 1R0R=-9 1R1R=-2 1R3R=-10 2R1R=-14 '
            '2R2R=-9 2R3R=-5 3R0R=-16 3R1R=-2 3R2R=-8 3R3R=-10',
    'right': '2N2R=-8 0R0R=-10 0R0V=-9 0R1R=-10 0R1V=-9 0R2R=-2 1R0R=-9 1R0V=-8 1R1R=-9 1R1V=-8 2R0R=-10 2R0V=-9 2R1R=-10 2R1V=-9 '
             '2R2R=-2'}.items()}


def close():
    """Cases (to the left?, state, left pairs, right pairs, flag), what can follow three pairs on each side, and the steps."""
    lefts, rights = defaultdict(set), defaultdict(set)
    lefts[0, 0, 0].add(0)
    wait_l, wait_r = defaultdict(set), defaultdict(set)
    cases, todo, edges = set(), [], set()

    def add(case, gain, source):
        edges.add((source, case, gain))
        if case not in cases:
            cases.add(case)
            todo.append(case)

    def allow(table, wait, key, value):
        if value not in table[key]:
            table[key].add(value)
            todo.extend(wait[key])

    for w in itertools.product(FRESH, repeat=3):
        rights[w, False] |= {(n, False) for n in FRESH}
        add((False, 3, (0, 0, 0), w, False), 0, None)
    while todo:
        case = todo.pop()
        left, q, (a, b, c), (x, y, z), flag = case
        if left:
            wait_l[a, b, c].add(case)
            back, q2, w = FROM_R[q, a % 4]
            old = WEIGHTS['left'].get((a, b), 0)
            for d in list(lefts[a, b, c]):
                if back:
                    n, f2 = right_label(a, w), flag or z % 4 == 2
                    allow(rights, wait_r, ((n, x, y), f2), (z, flag))
                    add((True, q2, (b, c, d), (n, x, y), f2), WEIGHTS['right'].get((n, x), 0) - old, case)
                else:
                    n = left_label(b, w)
                    allow(lefts, wait_l, (n, b, c), d)
                    add((False, q2, (n, b, c), (x, y, z), flag), WEIGHTS['left'].get((n, b), 0) - old, case)
        else:
            key = (x, y, z), flag
            wait_r[key].add(case)
            back, q2, w = FROM_L[q, x % 4]
            old = WEIGHTS['right'].get((x, y), 0) if x < 20 else -14 if x == 20 else -9 if q in (2, 3) else 0
            for m, f2 in list(rights[key]):
                if back:
                    n = w + 4 * (x // 4 if x < 20 else 4)
                    allow(rights, wait_r, ((n, y, z), flag), (m, f2))
                    add((True, q2, (a, b, c), (n, y, z), flag), WEIGHTS['right'].get((n, y), 0) - old, case)
                else:
                    n = left_label(a, w)
                    allow(lefts, wait_l, (n, a, b), c)
                    add((False, q2, (n, a, b), (y, z, m), f2), WEIGHTS['left'].get((n, a), 0) - old, case)
    return cases, lefts, rights, edges


def heights(cases, edges):
    """The least heights from 0 on for which no step lowers the sum."""
    high = dict.fromkeys(cases, 0)
    for _ in range(200):
        change = False
        for source, case, gain in edges:
            if source and high[source] - gain > high[case]:
                high[case], change = high[source] - gain, True
        if not change:
            return high
    raise SystemExit('the heights do not settle: wrong weights')


def number(*digits):
    n = 0
    for d in reversed(digits):
        n = 24 * n + d
    return n


def lean_lists(high, lefts, rights):
    def wrap(name, kind, text):
        out, line = [], '  '
        for word in text.split(' '):
            if len(line) + len(word) > 138:
                out.append(line.rstrip())
                line = '   '
            line += word + ' '
        return f'noncomputable def {name} : {kind} :=\n' + '\n'.join(out + [line.rstrip()]) + '\n'

    def rows(name, lists):
        return wrap(name, 'List (List Nat)', '[' + ', '.join('[' + ', '.join(map(str, sorted(r))) + ']' for r in lists) + ']')

    entries = sorted(32 * number(*ls, *rs, flag + 2 * (q + 6 * left)) + h for (left, q, ls, rs, flag), h in high.items())
    parts = []

    def tree(lo, hi, depth):
        """A search tree of entries[lo:hi]; the subtrees at depth 4 become definitions of their own."""
        if lo == hi:
            return '.leaf'
        mid = (lo + hi) // 2
        text = f'(.node {tree(lo, mid, depth + 1)} {entries[mid]} {tree(mid + 1, hi, depth + 1)})'
        if depth != 4:
            return text
        parts.append(wrap(f'table{len(parts)}', 'Tree', text[1:-1]))
        return f'table{len(parts) - 1}'

    top = wrap('table', 'Tree', tree(0, len(entries), 0)[1:-1])
    nexts = [[] for _ in range(32)]
    for (rs, flag), ms in rights.items():
        code = number(*rs, flag)
        nexts[code % 32] += [48 * code + m + 24 * f for m, f in ms]
    grams = [[] for _ in range(16)]
    for ls, ds in lefts.items():
        grams[number(*ls) % 16] += [number(*ls, d) for d in ds]
    return '\n'.join([*parts, top, rows('nexts', nexts), rows('grams', grams)])


def main():
    cases, lefts, rights, edges = close()
    high = heights(cases, edges)
    print(f'closed: {len(cases)} cases, heights 0 to {max(high.values())}')
    assert max(high.values()) < 32 and all(w <= 0 for w in WEIGHTS['right'].values())
    text = lean_lists(high, lefts, rights)
    lean = LEAN.read_text()
    if 'lean' in sys.argv:
        head, rest = lean.split('-- lists: begin\n')
        LEAN.write_text(head + '-- lists: begin\n' + text + '-- lists: end\n' + rest.split('-- lists: end\n')[1])
    else:
        assert re.sub(r'\s', '', text) in re.sub(r'\s', '', lean), 'the Lean file has other lists'
        print('same lists in lean/BlockTable.lean')


if __name__ == '__main__':
    main()
