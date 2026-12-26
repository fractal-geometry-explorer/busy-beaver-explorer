"""series.py : what can the right end meet in a round?  Arrivals in series, from one rest of the right end to the next.

    python3 series.py                       about 2 minutes: 3,000,000 tokens of the run of state A, and 500 random words
    python3 series.py 287400000 20000       so many tokens, and so many random words: about an hour

1. Every kind of arrival (arrivals.py) in the run of state A, with no other arrival after it: where does the right end come to rest (c/end_series.cpp)?
2. A series is a list of arrivals that begins when the end is at rest and lasts until it is at rest again.  What follows depends only on these, so a series that was
   there before brings nothing new.  How many series, and how many new ones, between the long rests of the run?
3. The same on random words: how many series are not in the run, and how many halts?
4. The walls and tokens that arrive in the run, drawn at random and at random times: do they halt the machine in another order?
"""
import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from arrivals import FIRST, random_run, read
from token_run import build

RESTS = '0101', '01010101001', '010001011001001'
SHORT, MIXED = 12, 1000000          # longest group of walls that is drawn in 4, and how many are drawn


def series(arrivals):
    """(tokens taken, the kinds in it) for each series"""
    found = []
    for taken, _, kind in arrivals:
        if not found or kind.rsplit(' ', 1)[1] in RESTS:
            found.append((taken, []))
        found[-1][1].append(kind)
    return [(taken, tuple(kinds)) for taken, kinds in found]


def ends(program, lines, *what):
    return subprocess.run([program, *what], input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True).stdout.splitlines()


def main():
    tokens, many = int(sys.argv[1]) if len(sys.argv) > 1 else 3000000, int(sys.argv[2]) if len(sys.argv) > 2 else 500
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(os.cpu_count()) as pool:
        token_run, end_series = build('token_run', folder), build('end_series', folder)
        real = pool.submit(read, token_run, 'A', tokens)

        def one(seed):
            arrivals, halt = random_run(token_run, folder, seed)
            return [kinds for _, kinds in series(arrivals or [])], halt and bool(arrivals)
        words = list(pool.map(one, range(FIRST, FIRST + many)))
        arrivals, rests, last = real.result()
        print('run of state A:', last)
        kinds = sorted({kind for _, _, kind in arrivals})
        print(f'  {len(kinds):,} kinds of arrival; alone the end comes to rest at', dict(Counter(ends(end_series, kinds, 'rest'))))
        known, before = set(), 0
        for _, end in rests + [(0, tokens)]:
            part = [kinds for taken, kinds in series(arrivals) if before < taken <= end]
            new = set(part) - known
            print(f'  up to {end:,} tokens: {len(part):,} series, {sum(len(x) == 1 for x in part):,} of one arrival, the longest of {max(map(len, part), default=0)}; '
                  f'{len(new)} new ones, {sum(len(x) == 1 for x in new)} of one arrival')
            known |= new
            before = end
        found = Counter(kinds in known for word, _ in words for kinds in word)
        print(f'{many:,} random words: {found.total():,} series, {found[False]:,} not in the run; {sum(halt for _, halt in words)} halts')
        pieces = sorted({kind.rsplit(' ', 1)[0] for kind in kinds if len(kind.split(' ')[0]) <= SHORT})
        for name, chosen in ('short groups of walls', pieces), ('single walls 010110', [x for x in pieces if x.startswith('010110 ')]):
            print(f'{len(chosen)} pieces of the run, {name}, in any order:', *ends(end_series, chosen, 'mix', str(MIXED), '1'), sep='\n  ')


if __name__ == '__main__':
    main()
