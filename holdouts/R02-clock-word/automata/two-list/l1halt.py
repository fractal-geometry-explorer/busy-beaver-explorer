"""Words of L1 on which the T14 machines halt, run on the machine itself, cell by cell: python3 l1halt.py

First a trip (one P-step, `0^6 F> 0 W` with the head kept in the six cells and the word) that halts, then tick starts
`E> 1^(6+4j) 0 W` on an otherwise blank tape that halt. Mirror image of 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF."""
import collections

M = '1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF'
T = {}
for q, part in enumerate(M.split('_')):
    for s in (0, 1):
        x = part[3 * s:3 * s + 3]
        T[q, s] = None if x == '---' else (int(x[0]), -1 if x[1] == 'R' else 1, 'ABCDEF'.index(x[2]))


def tape(runs):
    return [c for r in runs for c in [0] + [1] * r]


def run(cells, pos, state, wall):
    t, steps = collections.defaultdict(int, enumerate(cells)), 0
    while T[state, t[pos]]:
        t[pos], d, state = T[state, t[pos]]
        pos += d
        steps += 1
        if wall and pos < 0:
            return 'leaves the six cells', steps
        if wall and pos == 0 and state == 4 and [t[i] for i in range(7)] == [1] * 6 + [0]:
            return 'returns', steps
    return 'HALTS', steps


for w in ([1, 22, 1, 1, 2, 5, 2, 1, 1, 2], [1, 22, 1, 1, 2, 13, 1, 2]):
    assert all(r % 4 in (1, 2) for r in w) and w[-1] % 4 == 2
    print('trip into', w, '(%d cells):' % (len(tape(w)) - 1), *run([0] * 6 + tape(w), 6, 5, True), 'steps')
for j, w in ((2, [10, 1, 10, 1, 1, 2, 9, 1, 6]), (0, [1, 22, 1, 1, 2, 5, 2, 1, 1, 2]),
             (0, [5, 22, 1, 13, 13, 21, 1, 5, 1, 6])):
    assert all(r % 4 in (1, 2) for r in w) and w[-1] % 4 == 2
    print('tick start j = %d with' % j, w, 'on blank tape:', *run([1] * (6 + 4 * j) + tape(w), 0, 4, False), 'steps')
