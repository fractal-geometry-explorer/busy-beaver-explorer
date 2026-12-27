"""Check tapes found by c/failtapes.c: the word pass with exact integers, and the machine itself step by step.

usage: python3 py/failtapes_check.py WORD [STEPS]

Prints the round in which the word pass meets 111.  With STEPS, it also runs this machine and its two sisters
from 0^inf A> 1 0 WORD 0^inf for at most STEPS steps.  A round starts when the machine is in state A on the first cell
of `1 0 word`, two cells further left than before.
"""
import sys

MACHINES = ('1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---', '1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---',
            '1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---')


def meets_111(word, rounds=1000):
    """The first round whose pass meets 111, and the five cells there."""
    w = [int(c) for c in word]
    for r in range(1, rounds + 1):
        w = [1, 0] + w
        p, n = 0, 1
        while n:
            w += [0] * (p + 8 - len(w))
            if not w[p]:
                w[p] = 1
                n -= 1
            elif not w[p + 2]:
                w[p], w[p + 1] = 1 - n % 2, 0
                n = (n + 1) // 2
                p += 3
            elif w[p + 1]:
                return r, ''.join(map(str, w[p:p + 5]))
            elif not w[p + 3]:
                n *= 2
                p += 4
            else:
                w[p:p + 4] = 0, 0, 0, 1
                n -= 1
        while not w[-1]:
            w.pop()
    return None


def run(machine, word, steps):
    """(halted, steps made, round) for the machine itself."""
    table = [[None if s[0] == '-' or s[2] == '-' else (int(s[0]), 1 if s[1] == 'R' else -1, 'ABCDEF'.index(s[2]))
              for s in (row[:3], row[3:])] for row in machine.split('_')]
    tape = dict(enumerate(map(int, '10' + word)))
    pos = state = left = 0
    rounds = 1
    for i in range(steps):
        move = table[state][tape.get(pos, 0)]
        if move is None:
            return True, i + 1, rounds
        tape[pos], d, state = move
        pos += d
        if state == 0 and pos == left - 2 and tape.get(pos) and not tape.get(pos + 1):
            left, rounds = pos, rounds + 1
    return False, steps, rounds


if __name__ == '__main__':
    print('word pass:', meets_111(sys.argv[1]))
    if len(sys.argv) > 2:
        for m in MACHINES:
            halted, n, r = run(m, sys.argv[1], int(sys.argv[2]))
            print(m, f'halts at step {n:,}, round {r}' if halted else f'no halt in {n:,} steps, round {r}')
