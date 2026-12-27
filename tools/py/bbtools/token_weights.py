"""Weights of the token words of bbtools.tokens, and rounds whose last block is replaced by hostile digits.

Weight of a place: 1 at the front of the word, times 3 behind every digit, halved behind every separator.  One round's
front carries about (visits left) x (weight) unchanged, so a stop in the last block needs a word of large end weight.

usage: python3 -m bbtools.token_weights weights MACHINE ROUNDS   the run's largest end weight from round 100 on (600: seconds)
       python3 -m bbtools.token_weights hostile MACHINE SECONDS [SEED]
           follow the program from words of the run, but before most rounds overwrite the last block's digits (all but its
           last 1 to 5) with strings of the kind that can stop it; count the stops
       python3 -m bbtools.token_weights inside MACHINE SECONDS [SEED]   the same, overwriting the earlier blocks as well
"""
import random
import sys
import time

from bbtools import push
from bbtools.tokens import S, Stop, read, visits


def weights(word):
    """The weight of every place, the end of the word included."""
    out = [1.0]
    for t in word:
        out.append(out[-1] / 2 if t == S else out[-1] * 3)
    return out


def last_block(word):
    return len(word) - word[::-1].index(S)


def start(name):
    return read(push.TABLES[name][3])


def run(name, k):
    word, ends = start(name), []
    for r in range(1, k + 1):
        word = visits(name, word, 1)[0]
        if r >= 100:
            ends.append(weights(word)[-1])
    print('%s, rounds 100 to %d: end weight at most %.3f' % (name, k, max(ends)))


def hostile_digits(k, rnd):
    """k digits: 0s, a middle piece, 2s (see FrontStop.lean)."""
    zeros = rnd.choice([0, k, rnd.randint(0, k)])
    middle = rnd.choice([[], [], [1], [1, 1], [1, 2], [1, 0], [1] + [0] * rnd.randint(0, 4) + [1]])
    return ([0] * zeros + middle + [2] * k)[:k]


def hostile(name, seconds, seed, inside):
    rnd, word, words = random.Random(seed), start(name), []
    for r in range(1, 90):
        word = visits(name, word, 1)[0]
        if r >= 12:
            words.append(word)
    runs = rounds = stops = 0
    top, end = 0, time.time() + seconds
    while time.time() < end:
        word, runs = list(rnd.choice(words)), runs + 1
        for _ in range(30):
            at = last_block(word)
            size = len(word) - at
            if size > 1 and rnd.random() < .6:
                k = size - rnd.randint(1, min(5, size))
                word[at:at + k] = hostile_digits(k, rnd)
            if inside:
                i = at - 1
                while i > 0:
                    e = i
                    while i > 0 and word[i - 1] != S:
                        i -= 1
                    if e > i and rnd.random() < .5:
                        word[i:e] = hostile_digits(e - i, rnd)
                    i -= 1
            rounds += 1
            try:
                word = visits(name, word, 1)[0]
            except Stop:
                stops += 1
                break
            top = max(top, weights(word)[-1])
    print('%s, %s: %d runs, %d rounds, %d stops, end weight at most %.3f' % (
        name, 'all blocks overwritten' if inside else 'last block overwritten', runs, rounds, stops, top))


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == 'weights':
        run(sys.argv[2], int(sys.argv[3]))
    elif len(sys.argv) in (4, 5) and sys.argv[1] in ('hostile', 'inside'):
        hostile(sys.argv[2], float(sys.argv[3]), int((sys.argv + ['1'])[4]), sys.argv[1] == 'inside')
    else:
        sys.exit(__doc__)
