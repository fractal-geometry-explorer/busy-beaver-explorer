"""Runs a row found by onevisit.cpp step by step, with a simulator of its own: units, gaps, and what one visit from the left does.
The tape outside the row alternates; a head that leaves on the right comes back over the same cells.
usage: ./onevisit 30 | python3 halting_row.py"""
import sys

MACHINE = '1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB'
RULE = {}
for name, pair in zip('ABCDEF', MACHINE.split('_')):
    for bit in (0, 1):
        x = pair[3 * bit:3 * bit + 3]
        RULE[name, bit] = None if x == '---' else (int(x[0]), 1 if x[1] == 'R' else -1, x[2])


def words(row):
    """the row in words: lengths of the middles, and the gaps"""
    out = []; i = 0
    while i < len(row):
        j = i
        while j < len(row) and row[j:j + 3] != '111': j += 1
        if out or j > i: out.append('gap %d' % (j - i))
        i = j
        if i == len(row): break
        j = i + 3
        while row[j:j + 2] != '00': j += 2
        zeros = 4 if row[j:j + 4] == '0000' else 2
        out.append('111 (%d) %s' % (j - i - 3, '0' * zeros)); i = j + zeros
    return out


def visit(row, state, pad=400):
    n = len(row); t = [0] * pad + [int(c) for c in row] + [0] * pad
    for i in range(pad - 1, -1, -1): t[i] = 1 - t[i + 1]
    for i in range(pad + n, n + 2 * pad): t[i] = 1 - t[i - 1]
    for i in range(pad): t[i] ^= 1                      # already crossed by the head
    p = pad; steps = 0; crossed = {}
    while True:
        if p < 5: return 'leaves on the left after %d steps' % steps
        if p > len(t) - 5:                              # out on the right and back over the same cells
            back = len(t) - 6
            for i in range(p, len(t)): t[i] ^= 1
            for i in range(back + 1, len(t)): t[i] ^= 1
            p = back; state = 'C' if t[p] else 'B'; continue
        rule = RULE[state, t[p]]
        if rule is None: return 'HALTS after %d steps, %d cells from the left end of the row; no place was crossed more than %d times' % (steps, p - pad, max(crossed.values()))
        t[p], move, state = rule; steps += 1
        edge = max(p, p + move); crossed[edge] = crossed.get(edge, 0) + 1; p += move


if __name__ == '__main__':
    for line in sys.stdin:
        if 'a row that halts' not in line: continue
        row = line.split(': ')[1].strip().replace('(', '').replace(')', '')
        walls = [i for i in range(len(row) - 1) if row[i] == row[i + 1]]; row = row[walls[0]:walls[-1] + 2]
        print(len(row), 'cells:', ' '.join(words(row)))
        for state in 'AB': print('  head arrives in state', state + ':', visit(row, state))
