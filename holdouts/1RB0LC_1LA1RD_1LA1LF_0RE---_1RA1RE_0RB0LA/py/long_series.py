"""long_series.py : the longest series of arrivals at the right end (series.py) follow a rule with the number 5.

    python3 long_series.py              about 6 minutes: 59,400,000 tokens of the run of state A
    python3 long_series.py 59400000 20000   the rule up to arrival 20,000 instead of 4,000: 20 minutes more

In some series pairs of walls 010110010110 come every 3 visits, again and again, and the right end grows without a rest.  Count the arrivals from the first one with
the tokens 0 0 1 0 0 as n = 0.  From n = 6 on there is one visit more before arrival n if and only if 2n + 1 has an odd number of factors 5.
The tokens behind the walls are then 1 0 1 0 0, at the arrival before that 0 0 1 2, and 0 0 1 0 0 otherwise.
1. Is it so in the run of state A, and does c/end_series.cpp (long) make the same cells of the end from the rule alone?
2. The rule goes on: does the machine halt, how long does the end get, and how many forms do its last 320 cells have?
3. With the extra visits 5 or 10 arrivals apart at random: how often does it halt before arrival 400?
"""
import subprocess
import sys
import tempfile
from collections import Counter

from arrivals import read
from series import series
from token_run import build

PAIR = '010110010110'
PLAIN, BEFORE, AFTER = '0 0 1 0 0', '0 0 1 2', '1 0 1 0 0'
START, SEEN = 6, 320


def extra(n):
    n, fives = 2 * n + 1, 0
    while n % 5 == 0:
        n, fives = n // 5, fives + 1
    return fives % 2 == 1


def long_ends(program, end, last, *seed):
    """(arrival, cells of the end) by the rule; None for a halt"""
    with subprocess.Popen([program, 'long', str(last), *map(str, seed)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as run:
        run.stdin.write(end + '\n')
        run.stdin.close()
        for line in run.stdout:
            n, cells = line.split()
            yield int(n), None if cells == 'halt' else cells


def main():
    tokens, last = int(sys.argv[1]) if len(sys.argv) > 1 else 59400000, int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    with tempfile.TemporaryDirectory() as folder:
        token_run, end_series = build('token_run', folder), build('end_series', folder)
        arrivals, _, says = read(token_run, 'A', tokens)
        print('run of state A:', says)
        longest = max((kinds for _, kinds in series(arrivals)), key=lambda kinds: sum(kind.startswith(PAIR + ' ') for kind in kinds))
        parts = [(kind.split(' ')[0], ' '.join(kind.split(' ')[1:-1]), kind.split(' ')[-1]) for kind in longest]
        first = next(i for i, x in enumerate(parts) if x[:2] == (PAIR, PLAIN))
        parts = parts[first:]
        same = 0
        for n, end in long_ends(end_series, parts[START][2], len(parts)):
            if n == len(parts) or parts[n] != (PAIR, AFTER if extra(n) else BEFORE if extra(n + 1) else PLAIN, end):
                break
            same = n
        print(f'a series of {len(longest)} arrivals: walls, tokens and the end are as the rule says from arrival {START} to {same}')
        forms, new = set(), 0
        for n, end in long_ends(end_series, parts[START][2], last):
            if end is None:
                print(f'the rule leads to a halt after arrival {n:,}')
                return
            if len(end) >= SEEN and end[-SEEN:] not in forms:
                forms.add(end[-SEEN:])
                new = n
        print(f'the rule up to arrival {n:,}: no halt, {len(end):,} cells; the last {SEEN} cells have {len(forms)} forms, the last new one at arrival {new}')
        found = Counter(end is None for seed in range(1, 201) for _, end in long_ends(end_series, parts[START][2], 400, seed))
        print(f'extra visits at random: {found[True]} of {found.total()} halt before arrival 400')


if __name__ == '__main__':
    main()
