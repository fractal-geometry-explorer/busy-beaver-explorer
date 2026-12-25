"""end_halts.py : where do the rounds halt that begin with other words, and does the real run come near it?

    python3 end_halts.py            about 1 minute: 2,000 random words, and rounds 2 to 4 of the run
    python3 end_halts.py 12000 5    so many random words, and rounds 2 to 5: about 7 minutes

1. Random words of 5 to 40 tokens are followed round after round (c/far_walk.cpp, tape) until they have more than LONG tokens.  Only the first round is
   left out, so all words here have been made by a round, as those of the run.  Each word is counted once.  Where do the halts happen?
2. Nearly half of them go through the same few right ends (WAY).  How often does each of them come up: in these rounds, and in the run of state A?
   From the end WAY[3] on the halt is certain if no wall comes (lean/EndHalts.lean, `fatal_end`, five visits).
"""
import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from next_word import HERE, RESTS, walk
from walls_to_stretch import random_word

LONG = 1200
WAY = ['1001001001001001', '1011000100100100101001', '0010100101100100100101001', '01000101001010101010100100010110001']


def one_round(program, word):
    """the next word or None, what happens, and how often the right end comes to each place on the way"""
    enough = 4 * len(word) + 400
    with tempfile.NamedTemporaryFile('w') as f:
        f.write(' '.join(map(str, word + [1] * enough)))
        f.flush()
        out = subprocess.run([program, 'tape', f.name, str(enough), 'ends'], capture_output=True, text=True).stdout.splitlines()
    ends, last = [x[4:] for x in out if x.startswith('end ')], out[-1]
    places = [next((i for i, x in enumerate(WAY) if end.endswith(x)), None) for end in ends]
    came = Counter(p for p, before in zip(places, [None] + places) if p is not None and p != before)
    if last.startswith('HALT'):
        cells = last.split()[-1]
        at_end = bool(ends) and cells.endswith(ends[-1])
        return None, 'halt in the middle' if not at_end else 'halt after the last place' if 3 in places else 'another halt at the right end', came
    if last[0] in 'LRW':
        return None, 'a round of another form', came
    tape = [int(x) for x in last.split()]
    if set(tape) <= {1}:
        return [], 'only tokens 1 left', came
    first = next(i for i, x in enumerate(tape) if x != 1)
    behind = next(i for i, x in enumerate(reversed(tape)) if x != 1)
    return tape[first:len(tape) - behind], 'next word', came


def follow(program, seed):
    word, found = one_round(program, random_word(seed, (0, 1, 1, 1, 2)))[0], []
    while word and len(word) < LONG:
        after, what, came = one_round(program, word)
        found.append((tuple(word), what, came))
        word = after
    return found


def main():
    many, last = int(sys.argv[1]) if len(sys.argv) > 1 else 2000, int(sys.argv[2]) if len(sys.argv) > 2 else 4
    with tempfile.TemporaryDirectory() as d, ProcessPoolExecutor() as pool:
        program = os.path.join(d, 'far_walk')
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', program, os.path.join(HERE, '..', 'c', 'far_walk.cpp')], check=True)
        real = {k: pool.submit(real_round, program, k) for k in range(last, 1, -1)}
        rounds = {}
        for found in pool.map(follow, [program] * many, range(many), chunksize=4):
            for word, what, came in found:
                rounds[word] = what, came
        print(f'{len(rounds):,} rounds from words that a round has made, {sum(map(len, rounds)):,} tokens: {dict(Counter(w for w, _ in rounds.values()))}')
        print(f'  visits that come to each place on the way: {dict(sorted(sum((c for _, c in rounds.values()), Counter()).items()))}', flush=True)
        for k in range(2, last + 1):
            what, came = real[k].result()
            print(f'round {k} of the run: {what}; places on the way: {dict(sorted(came.items()))}', flush=True)


def real_round(program, k):
    """round k of the run of state A"""
    return one_round(program, walk(program, [0, 1], RESTS[k]))[1:]


if __name__ == '__main__':
    main()
