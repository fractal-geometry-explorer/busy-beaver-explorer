"""far_walk.py : both runs from blank tape to a million tokens and more, and every odd piece in them (c/far_walk.cpp).

    python3 far_walk.py             about 1 minute: 300,000 tokens
    python3 far_walk.py 1000000     about 2 minutes; the time grows like the square

A visit can halt only in or after a bad meeting right in front of what an earlier one has left (odd_pieces.py), and what comes of that is often an odd
piece.  c/far_walk.cpp works on groups of walls as groups.py does, but on the cells of each group and with the machine itself, about a hundred times faster.
1. Its steps at the left end are compared with those of groups.py, which works by the proved rules.
2. The odd pieces away from the right end: when they come up, for how many visits they last, and what is there afterwards.
   And how often 010 (110)^3 is there after a visit, and more than three times 110, which could halt the machine at once.
3. Are they the same in the two runs, and how many different ones are there?
4. The steps of the two runs side by side, for the first tokens taken: they differ only in the length of one long rest in each round, in which the
   number 0 meets the token 1 again and again (the gap of py/same_tape.py).  With X(0, M, b), b = 66 for A and 41 for B, the rest is linear in b, and
   the last column is the b for which it would have no length.  STEPS as second word: so many tokens instead of 300,000; 2450000 for six rounds, 10 minutes.
"""
import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor

from group_meetings import show
from groups import cut, run
from walk_rule import SKIP

HERE = os.path.dirname(os.path.abspath(__file__))
COMPARED = 6000
REST, SAME_FROM = '0 1', (152, 90)       # a step in a rest; from these steps on the two runs are compared


def names(cells):
    return show(cut(cells)) if set(cells) <= set('01') else cells


def rest_around(steps, i):
    first = last = i
    while steps[first - 1] == REST:
        first -= 1
    while last < len(steps) and steps[last] == REST:
        last += 1
    return first, last


def differences(a, b):
    """the rests that are longer in one run than in the other; None at the end if the runs differ in another way"""
    i, j = SAME_FROM
    while True:
        k = next((k for k, (x, y) in enumerate(zip(a[i:], b[j:])) if x != y), None)
        if k is None:
            return
        (p, i), (q, j) = rest_around(a, i + k), rest_around(b, j + k)
        if i == len(a) or j == len(b):
            return
        if i - p == j - q:
            yield None
            return
        yield p, i - p, q, j - q


def main():
    n, side = (int(sys.argv[i]) if len(sys.argv) > i else 300000 for i in (1, 2))
    with tempfile.TemporaryDirectory() as directory, ProcessPoolExecutor() as rules, ThreadPoolExecutor() as pool:
        exe = os.path.join(directory, 'far_walk')
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, os.path.join(HERE, '..', 'c', 'far_walk.cpp')], check=True)

        def far(state, tokens, *steps):
            done = subprocess.run([exe, state, str(tokens), *steps], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
            if done.returncode:
                sys.exit(f'{state}: {done.stdout[-2000:]}')
            return done.stdout.splitlines()

        slow = rules.map(run, [(f'{state} from blank tape', COMPARED) for state in 'AB'])
        runs = pool.map(lambda state: far(state, n), 'AB')
        for state, (_, steps, _) in zip('AB', slow):
            steps = [x for x in steps if x[0] != SKIP]
            same = [tuple(map(int, line.split())) for line in far(state, len(steps), 'steps')] == steps
            print(f'{state}: {len(steps)} steps compared with groups.py: {"the same" if same else "WRONG"}')
            assert same
        both = pool.map(lambda state: far(state, side, 'steps'), 'AB')
        pieces = []
        for state, (first, *lines) in zip('AB', runs):
            found = [line.split(' ', 3) for line in lines]
            print(f'{state}: {first}\n   {len(found)} odd pieces, no halt; visits they last:', dict(sorted(Counter(int(x[1]) for x in found).items())))
            for taken, visits, cells, then in found:
                print(f'   token {taken}: {names(cells)}; {visits} visits, then {names(then)}')
            pieces.append([tuple(x[1:]) for x in found])
        print(f'the two runs side by side, {side} tokens:')
        for found in differences(*both):
            print('   they differ in another way' if found is None else
                  '   rest at token {} of A: {} long, at token {} of B: {} long; '.format(*found) + f'none for b = {66 - 25 * found[1] / (found[1] - found[3]):.2f}')
            assert found
    k = min(map(len, pieces))
    print(f'the first {k} are {"the same" if pieces[0][:k] == pieces[1][:k] else "NOT the same"} in both runs, in the same order;',
          len({x[1] for run in pieces for x in run}), 'different ones')


if __name__ == '__main__':
    main()
