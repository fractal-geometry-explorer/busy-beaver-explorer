"""Check halting_tapes.txt with a plain simulator: python3 tools/oneside/check.py [halting_tapes.txt]

Each line: machine side tape.  The tape is the free side, read outward from the head; everything else is blank.  The machine must halt."""
import os
import sys


def halts(machine, side, tape, limit=10**8):
    rows = [[None if r[i] == '-' else (int(r[i]), 1 if r[i + 1] == 'R' else -1, 'ABCDEF'.index(r[i + 2])) for i in (0, 3)] for r in machine.split('_')]
    out = -1 if side == 'R' else 1  # where the free side lies
    ones = {out * (i + 1) for i, c in enumerate(tape) if c == '1'}
    pos = state = steps = 0
    while steps < limit:
        rule = rows[state][pos in ones]
        if rule is None:
            return steps + 1
        write, move, state = rule
        if write:
            ones.add(pos)
        else:
            ones.discard(pos)
        pos += move
        steps += 1
    return None


if __name__ == '__main__':
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'halting_tapes.txt')
    n = 0
    for line in open(path):
        m, side, tape = line.split()
        if not halts(m, side, '' if tape == '-' else tape):
            sys.exit(f'does not halt: {line}')
        n += 1
    print(n, 'tapes checked, all halt')
