"""next_word.py : how the word of a round comes from the word of the round before.

    python3 next_word.py            rounds 2 and 3, about 1 minute;  with 4 also a sample of round 4, about 2 minutes more

By longer_gap.py a round starts with a word W and a long stretch of tokens 1, and the next word depends on W alone.  So one round can be computed from W
and a stretch that is long enough (c/far_walk.cpp, tape).  Words are taken without the tokens 1 at both ends.  A run is a longest piece of equal tokens.
1. The words of the run of state A, taken in its long rests, are the ones that this gives.
2. Two tokens more in one run of 1s of W: is one run of the next word longer by ten tokens, and nothing else changed?  Where not, how much of the
   next word stays?  Runs of 20 and more that pass get 100 tokens more too.
3. All runs of 1s longer than CAP are made as short as CAP, or CAP + 1 if that is even: are the pieces of the next word still the same ones?
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from itertools import groupby

HERE = os.path.dirname(os.path.abspath(__file__))
RESTS = {2: 400, 3: 2000, 4: 10000, 5: 50000}      # in the run of A the first rest of so many tokens is the one before this round
CAPS = {2: (30, 60, 100), 3: (30, 40, 60, 100, 200), 4: (60, 100, 140, 200, 400)}
SAMPLE = {2: 1, 3: 4, 4: 40}                       # every so many runs are tested
LENGTHS = (1, 2, 6, 20, 10 ** 9)


def walk(program, tokens, rest):
    """the tokens on the tape after the first rest of this length, without 1s at the ends"""
    with tempfile.NamedTemporaryFile('w') as f:
        f.write(' '.join(map(str, tokens)))
        f.flush()
        out = subprocess.run([program, 'tape', f.name, str(rest)], capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError(out.stdout)
    tape = [int(x) for x in out.stdout.split()]
    if set(tape) <= {1}:
        return []
    first = next(i for i, x in enumerate(tape) if x != 1)
    last = next(i for i, x in enumerate(reversed(tape)) if x != 1)
    return tape[first:len(tape) - last]


def next_word(program, word):
    enough = 4 * len(word) + 400
    return walk(program, word + [1] * enough, enough)


def runs(word):
    return [(x, len(list(g))) for x, g in groupby(word)]


def tokens(pieces):
    return [x for x, n in pieces for _ in range(n)]


def longer(pieces, i, d):
    return tokens(pieces[:i] + [(1, pieces[i][1] + d)] + pieces[i + 1:])


def compare(old, new):
    """(the changes of the runs, None), or (None, how much of the runs of the old word comes before the first one of another token)"""
    if [x for x, _ in old] == [x for x, _ in new]:
        return [n - m for (_, m), (_, n) in zip(old, new) if m != n], None
    same = next((i for i, (p, q) in enumerate(zip(old, new)) if p[0] != q[0]), min(len(old), len(new)))
    return None, same / len(old)


def one_run(job):
    program, pieces, image, i = job
    changes, same = compare(image, runs(next_word(program, longer(pieces, i, 2))))
    passed = changes == [10]
    far = passed and pieces[i][1] >= 20 and compare(image, runs(next_word(program, longer(pieces, i, 100))))[0] == [500]
    return pieces[i][1], passed, far, same


def capped(job):
    program, pieces, image, cap = job
    short = tokens([(x, cap + (n - cap) % 2 if x == 1 and n > cap else n) for x, n in pieces])
    changes, _ = compare(image, runs(next_word(program, short)))
    return cap, len(short), changes is not None and all(c % 10 == 0 for c in changes)


def main():
    last = 4 if '4' in sys.argv[1:] else 3
    with tempfile.TemporaryDirectory() as d, ProcessPoolExecutor() as pool:
        program = os.path.join(d, 'far_walk')
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', program, os.path.join(HERE, '..', 'c', 'far_walk.cpp')], check=True)
        numbers = range(2, last + 2)
        words = dict(zip(numbers, pool.map(walk, [program] * len(numbers), [[0, 1]] * len(numbers), [RESTS[k] for k in numbers])))
        for k in range(2, last + 1):
            pieces, image = runs(words[k]), runs(next_word(program, words[k]))
            assert tokens(image) == words[k + 1], k
            print(f'round {k}: {len(words[k]):,} tokens in {len(pieces):,} runs; one round gives exactly the word of round {k + 1} '
                  f'({len(words[k + 1]):,} tokens, {len(image):,} runs)', flush=True)
            chosen = [i for i, (x, _) in enumerate(pieces) if x == 1][::SAMPLE[k]]
            if SAMPLE[k] > 1:
                chosen = sorted(set(chosen) | set([i for i, (x, n) in enumerate(pieces) if x == 1 and n >= 20][::SAMPLE[k] // 4]))
            results = list(pool.map(one_run, [(program, pieces, image, i) for i in chosen]))
            for low, high in zip(LENGTHS, LENGTHS[1:]):
                part = [r for r in results if low <= r[0] < high]
                far = f', {sum(r[2] for r in part)} also with 100 and 500' if low == 20 else ''
                print(f'  2 more in a run of {low}{" and more" if high > 10 ** 6 else f" to {high - 1}"}: '
                      f'10 more in one run and nothing else for {sum(r[1] for r in part)} of {len(part)}{far}')
            kept = sorted(r[3] for r in results if r[3] is not None)
            print(f'  otherwise the next word has other pieces ({len(kept)} times): {sum(s < 0.05 for s in kept)} times from its first 5% on, '
                  f'{sum(s < 0.5 for s in kept)} times from its first half on')
            for cap, size, same in pool.map(capped, [(program, pieces, image, c) for c in CAPS[k]]):
                print(f'  runs cut to {cap}: {size:,} tokens, the next word has {"the same" if same else "other"} pieces', flush=True)


if __name__ == '__main__':
    main()
