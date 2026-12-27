"""The weighted list of cases behind lean/GapBound.lean: how far the head can come back into a long gap.

As in way_back.py the tape is read in pairs of cells, and the moves over one pair come from the machine's table.  Here every pair also has a
label.  Left of the head, from the gap to the right: Z = the gap itself, a and b = the two pairs behind it, N = the 1s (pairs `10`) that follow
without a break, R = the rest.  A pair keeps its label when the head carries it to the right side, except that Z becomes R.

Every pair on the tape has a weight that depends on the next pair away from the head, and every case has a height.  In each step the sum does
not decrease.  A pair of the gap weighs 2, no pair right of the head weighs more than 0, and an untouched pair weighs at least -7.
So 2 G <= 7 T + 9 when the head has used up a gap of G pairs and has touched T pairs to its right.  The weights were found by linear programming; the
heights follow from them.

usage: gap_bound.py          checks the list, compares it with the Lean file, tests the bound on rows of blocks (a second)
       gap_bound.py lean     writes the lists into lean/GapBound.lean
"""
import itertools
import pathlib
import random
import re
import sys
from collections import defaultdict

from way_back import FROM_L, FROM_R

LEAN = pathlib.Path(__file__).resolve().parent.parent / 'lean' / 'GapBound.lean'
Z, A, B, N, R = range(5)          # labels; a pair with its label is the number pair + 4 * label
NAMES = {f'{p}{n}': p + 4 * i for i, n in enumerate('ZabNR') for p in range(4)}
WEIGHTS = {side: {(NAMES[w[:2]], NAMES[w[2:4]]): int(w[5:]) for w in text.split()} for side, text in {
    'left': '0Z0Z=2 1a0Z=2 3b0Z=4 0R1N=-1 2R1N=-8 3R1N=-2 3R3b=-2 0R0R=-7 0R1R=-5 1R0R=-6 1R1R=-4 1R3R=-7 2R1R=-6 2R2R=-7 '
            '2R3R=-6 3R0R=-5 3R1R=-4 3R2R=-8 3R3R=-7',
    'right': '0R0R=-7 0R1R=-7 0R2R=-2 1R0R=-7 1R1R=-7 2R0R=-9 2R1R=-9 2R2R=-4'}.items()}
FRESH = (0 + 4 * R, 1 + 4 * R)    # untouched pairs 00 and 10


def left_label(top, pair):
    """The pair written on top of the left side, with its label."""
    under = top // 4
    if under == Z:
        lab = Z if pair == 0 else B if pair == 3 else A
    elif under == A:
        lab = B
    else:
        lab = N if under in (B, N) and pair == 1 else R
    return pair + 4 * lab


def right_label(old, pair):
    return pair + 4 * (old // 4 or R)


def close():
    """Cases (to the left?, state, a, b, x, y, z, flag), left triples, what can follow three pairs on the right, and the steps."""
    lefts, rights = defaultdict(set), defaultdict(set)
    lefts[0, 0].add(0)
    wait_l, wait_r = defaultdict(set), defaultdict(set)
    cases, todo, edges = set(), [], set()

    def add(case, old, new, source):
        edges.add((source, case, old, new))
        if case not in cases:
            cases.add(case)
            todo.append(case)

    def allow(table, wait, key, value):
        if value not in table[key]:
            table[key].add(value)
            todo.extend(wait[key])

    for w in itertools.product(FRESH, repeat=3):
        rights[w, False] |= {(n, False) for n in FRESH}
        add((False, 3, 0, 0, *w, False), None, None, None)
    while todo:
        case = todo.pop()
        left, q, a, b, x, y, z, flag = case
        if left:
            wait_l[a, b].add(case)
            back, q2, w = FROM_R[q, a % 4]
            for c in list(lefts[a, b]):
                old = ('left', a, b)
                if back:
                    n, f2 = right_label(a, w), flag or z % 4 == 2
                    allow(rights, wait_r, ((n, x, y), f2), (z, flag))
                    add((True, q2, b, c, n, x, y, f2), old, ('right', n, x), case)
                else:
                    n = left_label(b, w)
                    allow(lefts, wait_l, (n, b), c)
                    add((False, q2, n, b, x, y, z, flag), old, ('left', n, b), case)
        else:
            key = (x, y, z), flag
            wait_r[key].add(case)
            back, q2, w = FROM_L[q, x % 4]
            for m, f2 in list(rights[key]):
                old = ('right', x, y)
                if back:
                    n = w + 4 * (x // 4)
                    allow(rights, wait_r, ((n, y, z), flag), (m, f2))
                    add((True, q2, a, b, n, y, z, flag), old, ('right', n, y), case)
                else:
                    n = left_label(a, w)
                    allow(lefts, wait_l, (n, a), b)
                    add((False, q2, n, a, y, z, m, f2), old, ('left', n, a), case)
    return cases, lefts, rights, edges


def weight(pair):
    return WEIGHTS[pair[0]].get(pair[1:], 0) if pair else 0


def heights(cases, edges):
    """The least heights from 0 on for which no step lowers the sum."""
    high = dict.fromkeys(cases, 0)
    for _ in range(200):
        change = False
        for source, case, old, new in edges:
            if source:
                need = high[source] + weight(old) - weight(new)
                if need > high[case]:
                    high[case], change = need, True
        if not change:
            return high
    raise SystemExit('the heights do not settle: wrong weights')


def lean_lists(high, lefts, rights):
    def lines(name, kind, rows):
        flat = '[' + ', '.join('[' + ', '.join(map(str, sorted(r))) + ']' for r in rows) + ']'
        out, line = [], '  '
        for word in flat.split(' '):
            if len(line) + len(word) > 138:
                out.append(line.rstrip())
                line = '   '
            line += word + ' '
        return f'def {name} : {kind} :=\n' + '\n'.join(out + [line.rstrip()]) + '\n'
    table = [[] for _ in range(64)]
    for (left, q, a, b, x, y, z, flag), h in high.items():
        code = a + 20 * (b + 20 * (x + 20 * (y + 20 * (z + 20 * (flag + 2 * (q + 6 * left))))))
        table[code % 64].append(16 * code + h)
    nexts = [[] for _ in range(32)]
    for ((x, y, z), flag), ms in rights.items():
        code = x + 20 * (y + 20 * (z + 20 * flag))
        nexts[code % 32] += [40 * code + m + 20 * f for m, f in ms]
    triples = [[a + 20 * (b + 20 * c) for (a, b), cs in lefts.items() for c in cs]]
    return (lines('table', 'List (List Nat)', table) + '\n' + lines('nexts', 'List (List Nat)', nexts) + '\n'
            + lines('triples', 'List (List Nat)', triples))


def depth(blocks, gap):
    """Pairs of the gap used up and pairs touched to the right before the head is 30 pairs deep in a long last block or the gap ends."""
    right = [0] + [p for b in blocks for p in [1] * b + [0]] + [1] * 60
    total, untouched = len(right), len(right)
    left, right, q, back, low = [0] * gap, right[::-1], 3, False, gap
    while left and untouched > 30:
        if back:
            back, q, w = FROM_R[q, left.pop()]
            low = min(low, len(left))
        else:
            back, q, w = FROM_L[q, right.pop()]
            untouched = min(untouched, len(right))
        (right if back else left).append(w)
    return gap - low, total - untouched


def main():
    cases, lefts, rights, edges = close()
    high = heights(cases, edges)
    start = min(high[c] for s, c, _, _ in edges if s is None)
    print(f'closed: {len(cases)} cases, heights 0 to {max(high.values())}, start {start}')
    for (side, x, y), w in ((('right', *k), w) for k, w in WEIGHTS['right'].items()):
        assert w <= 0 and (w >= -7 or not {x, y} <= set(FRESH))
    text = lean_lists(high, lefts, rights)
    lean = LEAN.read_text()
    if 'lean' in sys.argv:
        head, rest = lean.split('-- lists: begin\n')
        LEAN.write_text(head + '-- lists: begin\n' + text + '-- lists: end\n' + rest.split('-- lists: end\n')[1])
    else:
        assert re.sub(r'\s', '', text) in re.sub(r'\s', '', lean), 'the Lean file has other lists'
        print('same lists in lean/GapBound.lean')
    random.seed(1)
    worst = 0
    for k in range(1, 7):
        deepest = max((depth(row, 400), row) for row in itertools.product(range(4 if k > 4 else 9), repeat=k))
        print(f'{k} blocks, all rows with small sizes: at most {deepest[0][0]} pairs back, e.g. {deepest[1]}')
    for row in ([0], [0, 3], [7, 0, 3], [25, 7, 0, 3], [77, 25, 7, 0, 3], [233, 77, 25, 7, 0, 3]):
        print(f'{len(row)} blocks {row}: {depth(row, 3000)[0]} pairs back')
    for _ in range(20000):
        d, t = depth([random.choice((0, 1, 2, 3, random.randrange(30))) for _ in range(random.randrange(1, 9))], 900)
        worst = max(worst, d / t)
        assert 2 * d <= 7 * t + 9
    print(f'20,000 random rows: never more than {worst:.2f} pairs back for each pair touched')


if __name__ == '__main__':
    main()
