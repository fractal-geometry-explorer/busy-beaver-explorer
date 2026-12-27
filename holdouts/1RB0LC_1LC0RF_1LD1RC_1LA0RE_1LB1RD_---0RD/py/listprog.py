"""The list program of lean/ListProg.lean in Python (README.md, "The whole machine as a list program").

usage:
  python3 py/listprog.py check [N]    N random tapes: the list program against the machine, whole tape compared
  python3 py/listprog.py small [N]    how many of N random tapes with few blocks halt
"""
import random
import sys

MACHINE = '1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD'
TABLE = {}
for i, part in enumerate(MACHINE.split('_')):
    for r in (0, 1):
        x = part[3 * r:3 * r + 3]
        TABLE[i, r] = None if x[2] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)


def pop(c, n, xs, s):
    """The way back: runs come off the stack s two at a time until the first of the two is even."""
    while True:
        d, e, s = (s + [0, 0])[0], (s + [0, 0])[1], s[2:]
        if d % 2 == 0:
            return [e + 1] + s, n + c + d + 1, xs
        c, n, xs = e, 2, [n + c + d - 1] + xs


def step(st, m, xs):
    """One step from the stop (stack, first block, other blocks), m >= 3; both lists have the nearest number first."""
    if m == 3:
        return pop((st + [0])[0], (xs + [0])[0] + 4, xs[1:], st[1:])
    s, xs = [0, 0, 1] + st, [m - 4] + xs
    while True:
        x, xs = (xs + [0])[0], xs[1:]
        s = [1] * (x // 2) + s
        if x % 2 == 0:
            return pop(s[0], (xs + [0])[0] + 1, xs[1:], s[1:])
        s, xs = [(xs + [0])[0] + 2] + s, xs[1:]


def last(p):
    return p[1] == 4 and not p[2]


def cells(p):
    """The tape of a stop, as (cells, head)."""
    left = ''.join('1' * r + '0' for r in reversed(p[0]))
    return left + '0' + '1' * p[1] + ''.join('0' + '1' * x for x in p[2]), len(left)


def norm(tape, head):
    """The tape without its blank ends, and where the head is on it."""
    i = tape.find('1')
    return tape.strip('0'), head - i


def check(n, seed=1):
    """After each list step the machine has to pass through the tape that the list program gives."""
    rnd = random.Random(seed)
    for _ in range(n):
        p = ([rnd.choice((0, 1, 1, 1, 2, 3, 4)) for _ in range(rnd.randint(0, 9))], rnd.choice([3, 3, 3] + list(range(4, 20))),
             [rnd.choice((1, 2, 3, 3, 3, 4, 5, 6, 7, 7, 8, 9, 11)) for _ in range(rnd.randint(0, 9))])
        if last(p):
            continue
        q = step(*p)
        want = norm(*cells(q))
        t, h = cells(p)
        pad = 40
        tape = [0] * pad + [int(c) for c in t] + [0] * pad
        h, s, k = h + pad, 0, 0
        while True:
            w, d, s = TABLE[s, tape[h]]
            tape[h] = w
            h += d
            k += 1
            if s == 0 and tape[h] == 0 and norm(''.join(map(str, tape)), h) == want:
                break
            if k > 20000:
                sys.exit(f'DIFFERENT: {p} should lead to {q}')
    print(f'{n} random tapes: the machine reaches the next stop of the list program every time')


def small(n, seed=2):
    rnd = random.Random(seed)
    for blocks in range(0, 13):
        halted, longest = 0, 0
        for _ in range(n):
            p = ([rnd.choice((1, 1, 1, 2, 2, 3, 5)) for _ in range(rnd.randint(0, 10))], rnd.randint(3, 12),
                 [rnd.choice((3, 3, 3, 3, 7, 7, 11, 15)) for _ in range(blocks)])
            for k in range(300):
                if last(p):
                    halted += 1
                    longest = max(longest, k)
                    break
                p = step(*p)
        print(f'{blocks + 1:3d} blocks: {halted} of {n} halt within 300 stops (the slowest after {longest})', flush=True)


if __name__ == '__main__':
    mode, n = (sys.argv + ['check'])[1], int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    {'check': check, 'small': small}[mode](n)
