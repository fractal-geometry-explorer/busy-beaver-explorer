"""Iterate DeepMind's map DM.next of lean/DMMap.lean (transcribed case for case) from A(2, 0).

usage: python3 dmorbit.py N        # N iterations; prints HALT if some A(a, a) is reached
"""
import sys
import time


def main():
    n_max = int(float(sys.argv[1]))
    t = time.time()
    s = ('A', 2, 0)
    i = 0
    while i < n_max:
        if s[0] == 'A':
            _, a, b = s
            if a < b:
                s = ('A', 2 * a + 2, b - a - 1)
            elif a == b:
                print('HALT at', i, s)
                break
            elif (a - b - 1) % 2 == 0:
                s = ('A', (a - b - 1) + 2, 2 * b + 2)
            else:
                s = ('B', 2, a - b - 1, b + 1)
        else:
            _, a, b, c = s
            if a < b:
                s = ('B', 2 * a + 2, b - a - 1, c)
            elif a == b:
                s = ('A', 2, 4 * a + 2 * c + 6)
            else:
                s = ('A', 2, 2 * a + 2 * c + 2)
        i += 1
    print('iterations', i, 'state bits', [x.bit_length() for x in s[1:]], 'secs', round(time.time() - t))


if __name__ == '__main__':
    main()
