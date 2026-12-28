"""Tapes like those of 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB, for tools/lean/stream/many.sh (which of them halt?).

usage: python3 similar.py random N   `0 0 V` with V 3 to 20 random runs of 1s (1, 3, 5, 7, 9 or 11, the last one 6)
       python3 similar.py real N     the machine's own rebuilds 1 to 13 after step 161,244, N tapes each, with a random
                                     number of the same length in the left counter when the rebuild comes
"""
import random
import sys

import rounds


def tape(v):
    return '00' + '0'.join('1' * x for x in v)


def real(n):
    v = [int(x) for x in rounds.PLAIN[161244].split()]
    for _ in range(13):
        _, cells, top, m = rounds.R.situation(v, ('', 'B'))
        got = 0
        for _ in range(4 * n):
            r = random.getrandbits(m.bit_length() - 1) | 1 << (m.bit_length() - 1)
            left = [int(x) for x in bin(r)[2:] for _ in (0, 1)] + [0, 1]
            w = rounds.way_back(left, list(cells), list(top), 200000)
            if w and got < n:
                got += 1
                print(tape(w))
        v = rounds.next_round(v)[1]


if __name__ == '__main__':
    random.seed(7)
    if sys.argv[1] == 'real':
        real(int(sys.argv[2]))
    else:
        for _ in range(int(sys.argv[2])):
            print(tape([random.choice([1, 1, 3, 3, 5, 5, 5, 7, 9, 11]) for _ in range(random.randint(3, 20))] + [6]))
