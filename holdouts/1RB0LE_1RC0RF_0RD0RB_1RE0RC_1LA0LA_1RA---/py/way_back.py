"""The closed list of cases behind lean/WayBack.lean: the way back of the head over any blocks of pairs.

The tape is read in pairs of cells, 0 = 00, 1 = 10, 2 = 01, 3 = 11.  The moves over one pair are taken from the machine's table.  Start in
state D with only 0s to the left and any pairs 0 and 1 to the right.  A case is the direction, the state, two pairs left of the head, three right
of it, and whether there is a 2 further right.  Which pair can stand to the left of two others is learned on the way.  The search ends with 374
cases and no halt; the script compares them with the list in the Lean file and then tests them on random runs.

usage: way_back.py          (a few seconds)
       way_back.py list     (also prints the list as it stands in Lean)
"""
import itertools
import pathlib
import random
import re
import sys
from collections import defaultdict

HERE = pathlib.Path(__file__).resolve().parent
TM = HERE.parent.name.split('_')
CELLS = [(0, 0), (1, 0), (0, 1), (1, 1)]


def move(state, pair, pos):
    """Run inside one pair from cell `pos`: (to the left?, state, pair left behind), or None for a halt."""
    cells = list(CELLS[pair])
    while 0 <= pos < 2:
        act = TM[state][3 * cells[pos]:][:3]
        if act == '---':
            return None
        cells[pos] = int(act[0])
        pos += 1 if act[1] == 'R' else -1
        state = 'ABCDEF'.index(act[2])
    return pos < 0, state, CELLS.index(tuple(cells))


FROM_L = {(q, p): move(q, p, 0) for q in range(6) for p in range(4)}
FROM_R = {(q, p): move(q, p, 1) for q in range(6) for p in range(4)}
BEHIND = {True: [(2, True), (2, False), (0, True)], False: [(0, False), (1, False)]}


def close():
    """All cases (to the left?, state, a, b, x, y, z, flag) with a, x next to the head, and the allowed triples (a, b, c)."""
    third = {(0, 0, 0)}
    waiting = defaultdict(set)    # cases going left, by the pairs (a, b)
    todo = [(False, 3, 0, 0, x, y, z, False) for x, y, z in itertools.product((0, 1), repeat=3)]
    cases = set(todo)

    def add(case):
        if case not in cases:
            cases.add(case)
            todo.append(case)

    def allow(a, b, c):
        if (a, b, c) not in third:
            third.add((a, b, c))
            todo.extend(waiting[a, b])

    while todo:
        case = todo.pop()
        left, q, a, b, x, y, z, flag = case
        if not left:
            out = FROM_L[q, x]
            assert out, f'halt in {case}'
            back, q2, w = out
            if back:
                add((True, q2, a, b, w, y, z, flag))
            else:
                allow(w, a, b)
                for n, f in BEHIND[flag]:
                    add((False, q2, w, a, y, z, n, f))
            continue
        waiting[a, b].add(case)
        out = FROM_R[q, a]
        assert out, f'halt in {case}'
        back, q2, w = out
        for c in [c for c in range(4) if (a, b, c) in third]:
            if back:
                assert z != 3 and not (z == 1 and flag), f'pair out of place in {case}'
                add((True, q2, b, c, w, x, y, flag or z == 2))
            else:
                allow(w, b, c)
                add((False, q2, w, b, x, y, z, flag))
    return cases, third


def code(case):
    left, q, a, b, x, y, z, flag = case
    return x + 4 * y + 16 * z + 64 * flag + 128 * (a + 4 * b) + 2048 * q + 12288 * left


def test(cases, rows):
    """Random rows of blocks behind blank tape: every configuration at a pair border must be in the list."""
    seen = set()
    for _ in range(rows):
        left, right, q, back = [0] * 6, [], 3, False
        for _ in range(random.randrange(1, 12)):
            right += [1] * random.choice((0, 0, 1, 2, 3, random.randrange(30))) + [0]
        right += [1] + [0] * 6
        right.reverse()
        for _ in range(3000):
            if len(right) < 5:
                right = [0] * 9 + right
            if len(left) < 5:
                left = [0] * 9 + left
            a, b, x, y, z = left[-1], left[-2], right[-1], right[-2], right[-3]
            case = (back, q, a, b, x, y, z, 2 in right[:-3])
            assert case in cases, case
            seen.add(case)
            if back:
                back, q, w = FROM_R[q, left.pop()]
            else:
                back, q, w = FROM_L[q, right.pop()]
            (right if back else left).append(w)
    return len(seen)


def main():
    cases, third = close()
    codes = sorted(map(code, cases))
    mask = sum(1 << a + 4 * b + 16 * c for a, b, c in third)
    print(f'closed: {len(cases)} cases, {len(third)} triples on the left, no halt')
    if 'list' in sys.argv:
        print(codes, mask)
    lean = (HERE.parent / 'lean' / 'WayBack.lean').read_text()
    listed = [int(n) for n in re.findall(r'\d+', lean.split('def cases374 : List Nat :=')[1].split(']')[0])]
    assert listed == codes and f'Nat.testBit {mask} ' in lean, 'the Lean file has another list'
    print('same list in lean/WayBack.lean')
    random.seed(1)
    print(f'random runs: 1,000 rows of blocks, {test(cases, 1000)} of the cases met, none outside the list')


if __name__ == '__main__':
    main()
