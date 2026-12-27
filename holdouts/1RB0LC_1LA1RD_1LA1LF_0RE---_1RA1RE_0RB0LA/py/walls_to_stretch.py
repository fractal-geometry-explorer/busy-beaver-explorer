"""walls_to_stretch.py : what comes to a long stretch of tokens 1 when any word stands in front of it?

    python3 walls_to_stretch.py     about 4 minutes

The proof in lean/LongerGap.lean needs of a round only this: walls come to the stretch as one of its gears, and at the end the number 0 meets tokens 1 only.
Here this is asked for words that have nothing to do with the runs, and for pieces of the word of round 3.
1. Random words with SEEN tokens of the stretch behind them (`Work` of longer_gap.py): are all walls gears, and does the left end come to rest?
2. Random words of 5 to 40 tokens, round after round with a stretch that is long enough (c/far_walk.cpp, tape), until the word has more than LONG tokens.
   In how many rounds does something else happen: a halt, a left end that goes through the stretch with a number other than 0, or a right end of another form?
   And how many of these words get to the word of round 2 of the run from blank tape itself?
3. How many tokens of the stretch have to be seen for 1?  For the words of rounds 2 and 3, and for shorter words that come up in 2.
"""
import os
import random
import subprocess
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor

from longer_gap import Work, all_done
from next_word import HERE, RESTS, next_word, walk

SEEN, LONG, MOST = 800, 3500, 1600
LETTERS = {'0 and 1': (0, 1), '0 to 2': (0, 1, 2), '0 to 2, many 0': (0, 0, 0, 1, 2), '0 to 3': (0, 1, 1, 2, 3)}
SIZES = (0, 30, 100, 300, 1000, 10 ** 9)


def settles(word, seen):
    """does the left end come to rest, with nothing but gears at the unseen tape?  True, or what else happens"""
    tape, j, rest = Work(list(word) + [1] * seen), 0, 0
    try:
        for _ in range(3 * len(word) + 2 * seen + 2000):
            before = j
            j, z = tape.step(j)
            rest = rest + 1 if (before, z) == (0, 1) else 0
            if rest >= 50 and rest % 25 == 0:
                done = all_done(tape)
                if done.writes == 0 and {x for g in done.groups for x in g.walls + g.tokens} == {1}:
                    return True
    except AssertionError as reason:
        return str(reason).split(':')[0]
    return 'no rest'


def random_word(seed, letters):
    r = random.Random(seed)
    return [r.choice(letters) for _ in range(r.choice((5, 10, 20, 40)))]


def piece(seed, word):
    r = random.Random(seed)
    n = r.choice((5, 10, 20, 40))
    i = r.randrange(len(word) - n)
    return word[i:i + n]


def rounds(program, seed):
    """the words of the rounds from a random word, and what stops them"""
    words = [random_word(seed, (0, 1, 1, 1, 2))]
    while words[-1] and len(words[-1]) < LONG:
        try:
            words.append(next_word(program, words[-1]))
        except RuntimeError as reason:
            return words, str(reason).split(' after ')[0]
    return words, None if words[-1] else 'only tokens 1 in the next word'


def needed(word):
    """tokens of the stretch that have to be seen, up to about 5%; None if more than MOST"""
    low, high = 0, 50
    while settles(word, high) is not True:
        low, high = high, 2 * high
        if high > MOST:
            return None
    while high - low > high // 20:
        middle = (low + high) // 2
        low, high = (low, middle) if settles(word, middle) is True else (middle, high)
    return high


def size(word):
    return next(i for i, n in enumerate(SIZES[1:]) if len(word) < n)


def main():
    with tempfile.TemporaryDirectory() as d, ProcessPoolExecutor() as pool:
        program = os.path.join(d, 'far_walk')
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', program, os.path.join(HERE, '..', 'c', 'far_walk.cpp')], check=True)
        second, third = (walk(program, [0, 1], RESTS[k]) for k in (2, 3))

        for name, letters in LETTERS.items():
            words = [random_word(seed, letters) for seed in range(300)]
            print(f'words of {name}: {dict(Counter(pool.map(settles, words, [SEEN] * 300, chunksize=5)))}')
        words = [piece(seed, third) for seed in range(300)]
        print(f'pieces of the word of round 3: {dict(Counter(pool.map(settles, words, [SEEN] * 300, chunksize=5)))}', flush=True)

        many, there, table, some = 1000, 0, defaultdict(Counter), {}
        for words, stop in pool.map(rounds, [program] * many, range(many), chunksize=4):
            there += second in words
            words = [w for w in words if w]
            for w in words[:-1]:
                table[size(w)]['next word'] += 1
                some.setdefault(tuple(w))
            if stop:
                table[size(words[-1])][stop] += 1
        for i in sorted(table):
            print(f'rounds from words of {SIZES[i]} tokens and more: {dict(table[i])}')
        print(f'{there} of {many} random words get to the word of round 2 of the run from blank tape', flush=True)

        tested = [(k, w, n) for k, w, sizes in ((2, second, (300, 400, 500)), (3, third, (500, 700))) for n in sizes]
        for (k, w, n), result in zip(tested, pool.map(settles, [t[1] for t in tested], [t[2] for t in tested])):
            print(f'word of round {k}, {len(w)} tokens, with {n} tokens of the stretch seen: {"settles" if result is True else result}', flush=True)
        for i in range(len(SIZES) - 2):
            words = [w for w in some if size(w) == i][:24]
            found = sorted(MOST if n is None else n for n in pool.map(needed, words))
            print(f'words of {SIZES[i]} tokens and more: median {found[len(found) // 2]}, most {found[-1]} ({len(found)} words)', flush=True)


if __name__ == '__main__':
    main()
