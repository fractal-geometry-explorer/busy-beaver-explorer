"""ladders.py : where do the long series of arrivals at the right end (series.py) come from?

    python3 ladders.py                      about 3 minutes: arrivals in 13,000,000 tokens of the run of state A
    python3 ladders.py B 165200000          the run of state B and so many tokens: about half an hour

1. A ladder is a row 1 1+j 1 1+j ... in front of the left end with the number j > 0.  Does the left end keep its number there and send j walls for each token?
2. In a run, a ladder shows as many steps with the same number j > 0 and the token 1.  What is sent then arrives when the left end is about five times as far.
   Take each stretch of LONG arrivals or more that are all alike (or all pairs of walls, for the series of long_series.py).  Is there a ladder with j walls for each token,
   at most SLACK tokens longer, at the right place?  How many would have one by chance, with the places moved by 5% or 10%?
3. Which series of LONG arrivals or more are not mostly of such stretches, now of 3 arrivals or more?
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

from long_series import PAIR
from series import series
from token_run import build

LONG, SLACK, NEAR = 20, 8, (4.92, 5.02)


def steps(program, start, tokens):
    """(number, token, how often) at the left end"""
    out = subprocess.run([program, start, str(tokens), 'steps'], capture_output=True, text=True, check=True).stdout.splitlines()
    return [tuple(map(int, line.split())) for line in out[:-1]]


def read(program, start, tokens):
    """(tokens taken, visits to the end since the last one, kind) of each arrival, and what the program says last;
    without those of the visits that are owed at the end, which have no time"""
    *lines, last = subprocess.run([program, start, str(tokens), 'arrivals'], capture_output=True, text=True, check=True).stdout.splitlines()
    parts = [line.split(' ', 3) for line in lines]
    return [(int(taken), int(visits), kind) for taken, visits, _, kind in parts if int(taken) < tokens], last


def rows_kept(program, folder):
    """1: the lengths of rows and the numbers for which it is so"""
    good = 0
    for j in range(1, 6):
        for pairs in range(1, 41):
            name = os.path.join(folder, f'{j}_{pairs}')
            with open(name, 'w') as f:
                f.write(' '.join(map(str, [1 + j] + [1, 1 + j] * pairs + [0] * j + [1] * 400)))
            good += steps(program, name, 2 * pairs + 1) == [(0, 1 + j, 1), (j, 1, 2 * pairs)]
    return good


def ladders(found):
    """(tokens taken before it, walls for each token, tokens in it)"""
    taken, rows = 0, []
    for j, z, often in found:
        if j and z == 1 and often >= LONG:
            rows.append((taken, j, often))
        taken += often
    return rows


def alike(arrivals, least=LONG):
    """(tokens taken, walls in each, how many, number of the first one) of the long stretches"""
    found, i = [], 0
    while i < len(arrivals):
        walls, k = arrivals[i][2].split(' ')[0], i + 1
        if walls == PAIR:
            while k < len(arrivals) and arrivals[k][1] <= 4 and arrivals[k][2].startswith(PAIR + ' '):
                k += 1
        else:
            while k < len(arrivals) and arrivals[k][1:] == arrivals[i][1:]:
                k += 1
        if k - i >= least:
            found.append((arrivals[i][0], 1 + (walls == PAIR), k - i, i))
        i = k
    return found


def with_source(stretches, rows, moved=1.0):
    return [s for s in stretches if any(j == s[1] and 0 <= often - s[2] <= SLACK and NEAR[0] * at < s[0] * moved < NEAR[1] * at for at, j, often in rows)]


def main():
    state, tokens = (sys.argv[1], int(sys.argv[2])) if len(sys.argv) > 2 else ('A', 13000000)
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(2) as pool:
        program = build('token_run', folder)
        print(f'rows 1 1+j: the left end keeps its number in {rows_kept(program, folder)} of 200')
        left = pool.submit(steps, program, state, tokens * 10 // 49)
        arrivals, says = read(program, state, tokens)
        rows = ladders(left.result())
    print(f'run of state {state}: {says}')
    print('longest ladders (tokens taken, walls for each token, tokens in it):', sorted(rows, key=lambda x: -x[2])[:4])
    stretches = alike(arrivals)
    good = with_source(stretches, rows)
    print(f'{len(stretches)} long stretches, {len(good)} with a ladder at the right place;',
          'moved by -10%, -5%, 5%, 10%:', *(len(with_source(stretches, rows, x)) for x in (0.9, 0.95, 1.05, 1.1)))
    print('without:', [s[:3] for s in stretches if s not in good])
    print('longest:', sorted((s[:3] for s in stretches), key=lambda x: -x[2])[:4])
    inside = [0] * len(arrivals)
    for _, _, many, i in alike(arrivals, 3):
        inside[i:i + many] = [1] * many
    at, mixed, long = 0, [], 0
    for taken, kinds in series([(taken, 0, kind) for taken, _, kind in arrivals]):
        if len(kinds) >= LONG:
            long += 1
            if 2 * sum(inside[at:at + len(kinds)]) < len(kinds):
                mixed.append((taken, len(kinds)))
        at += len(kinds)
    print(f'{long} series of {LONG} arrivals or more; not mostly of stretches of 3 or more: {mixed}')


if __name__ == '__main__':
    main()
