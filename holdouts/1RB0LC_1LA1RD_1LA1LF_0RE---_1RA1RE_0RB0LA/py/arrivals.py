"""arrivals.py : how often does something new come to the right end, and what comes before a halt on similar tapes?

    python3 arrivals.py                     about 2 minutes: 3,000,000 tokens of the run of state A, and 500 random words
    python3 arrivals.py 287400000 20000     so many tokens, and so many random words: about an hour

Alone the right end goes round in a cycle.  It leaves the cycle only when the next group of walls meets it: an arrival (c/token_run.cpp, arrivals).
Its kind is the walls that come, the tokens right behind them and the cells of the end at that moment.
1. The run of state A: how many arrivals between the long rests, how many of the most common kind, and how many kinds that were not there before?
2. Random words of 5 to 40 tokens (walls_to_stretch.py) followed for TOKENS tokens: arrivals after the first rest of REST tokens, when a round has made the word;
   how many are of a kind that the run of state A has too, and what was the last one before a halt?
"""
import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from token_run import build
from walls_to_stretch import random_word

TOKENS, REST, FIRST = 20000, 200, 100000
LIMIT = 'ulimit -v 2000000; exec timeout 5 "$0" "$@"'       # a left end that goes through the stretch with another number than 0 is given up


def read(program, *what, shell=()):
    """arrivals (tokens taken, times at place 0, kind), the ends of the long rests, and what the program says last"""
    run = subprocess.run([*shell, program, *map(str, what), 'arrivals'], capture_output=True, text=True)
    *lines, last = run.stdout.splitlines() or ['']
    arrivals = []
    for line in lines:
        taken, _, place, kind = line.split(' ', 3)
        arrivals.append((int(taken), int(place), kind))
    rests = [(int(x[1]), int(x[4])) for x in map(str.split, run.stderr.splitlines()) if x[0] == 'rest']
    return arrivals, rests, last


def random_run(program, folder, seed):
    word, name = random_word(seed, (0, 1, 1, 1, 2)), os.path.join(folder, str(seed))
    with open(name, 'w') as f:
        f.write(' '.join(map(str, word + [1] * (4 * len(word) + 400))))
    arrivals, rests, last = read(program, name, TOKENS, shell=['bash', '-c', LIMIT])
    os.remove(name)
    if not last.startswith('HALT') and 'no halt' not in last:
        return None, False
    start = next((end for length, end in rests if length >= REST), None)
    return [x for x in arrivals if start is not None and x[0] > start], last.startswith('HALT')


def main():
    tokens, many = int(sys.argv[1]) if len(sys.argv) > 1 else 3000000, int(sys.argv[2]) if len(sys.argv) > 2 else 500
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(os.cpu_count()) as pool:
        program = build('token_run', folder)
        real = pool.submit(read, program, 'A', tokens)
        found = list(pool.map(lambda seed: random_run(program, folder, seed), range(FIRST, FIRST + many)))
        arrivals, rests, last = real.result()
    print('run of state A:', last)
    common, known, before = Counter(kind for _, _, kind in arrivals).most_common(1)[0][0], set(), 0
    for _, end in rests:
        part = [x for x in arrivals if before < x[0] <= end]
        kinds = {kind for _, _, kind in part}
        print(f'  up to {end:,} tokens: {len(part):,} arrivals, {sum(kind == common for _, _, kind in part):,} of the kind {common!r}, '
              f'{len(kinds - known)} new kinds, {sum(place for _, place, _ in part)} times at place 0')
        known |= kinds
        before = end
    known |= {kind for _, _, kind in arrivals}
    good = [(a, halt) for a, halt in found if a is not None]
    kinds = [kind for a, _ in good for _, _, kind in a]
    old = sum(kind in known for kind in kinds)
    print(f'{many:,} random words, {many - len(good)} given up: {len(kinds):,} arrivals, {old:,} of kinds that the run of state A has too; '
          f'{sum(place for a, _ in good for _, place, _ in a):,} times at place 0')
    lasts = [a[-1][2] for a, halt in good if halt and a]
    print(f'{len(lasts)} halts, the last arrival before it of a kind that the run has too: {sum(kind in known for kind in lasts)}')


if __name__ == '__main__':
    main()
