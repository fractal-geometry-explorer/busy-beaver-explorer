"""token_run.py : both runs from blank tape very far out, in search of a halt (c/token_run.cpp).

    python3 token_run.py                    about 2 minutes: 3,000,000 tokens in both runs
    python3 token_run.py 12000000 5000      so many tokens, and so many random words: about 10 minutes

c/token_run.cpp takes many equal visits to a group of walls as one, so that a round costs about five times as much as the one before, not 25 times.
1. Is it right?  Its steps at the left end are compared with those of c/far_walk.cpp, in both runs.
2. Does it find a halt?  Random words of 5 to 40 tokens (walls_to_stretch.py) with tokens 1 behind them, followed by both programs: where
   far_walk.cpp finds a halt, token_run.cpp must find one after the same number of tokens.  It may find more, as it does all visits that are owed.
3. Both runs as far as asked, with the end of the long rest in each round.
"""
import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from walls_to_stretch import random_word

HERE = os.path.dirname(os.path.abspath(__file__))
COMPARED, REST, FIRST = 60000, 2500, 1000


def build(name, folder):
    program = os.path.join(folder, name)
    subprocess.run(['g++', '-O3', '-std=c++17', '-o', program, os.path.join(HERE, '..', 'c', name + '.cpp')], check=True)
    return program


def output(*command):
    return subprocess.run([str(x) for x in command], capture_output=True, text=True).stdout.splitlines()


def same_steps(far_walk, token_run, state):
    """number of steps compared"""
    slow = [tuple(map(int, line.split())) for line in output(far_walk, state, COMPARED, 'steps')]
    fast = []
    for line in output(token_run, state, COMPARED, 'steps')[:-1]:
        j, z, times = map(int, line.split())
        fast += [(j, z)] * times
    assert slow == fast, state
    return len(fast)


def halts(far_walk, token_run, folder, seed):
    """what happens to a random word; a halt must be found by both programs"""
    word, name = random_word(seed, (0, 1, 1, 1, 2)), os.path.join(folder, str(seed))
    with open(name, 'w') as f:
        f.write(' '.join(map(str, word + [1] * (4 * len(word) + 400))))
    slow = output(far_walk, 'tape', name, REST)[-1]
    seen = int(slow.split(' after ')[1].split()[0]) if ' after ' in slow else REST
    halt = slow.startswith('HALT')
    fast = output(token_run, name, seen)[-1]
    os.remove(name)
    assert fast.startswith('HALT') or not halt and fast.startswith(f'{seen} tokens taken, no halt'), (seed, slow, fast)
    return 'halt in both' if halt else 'halt found only by token_run' if fast.startswith('HALT') else 'no halt'


def main():
    tokens, many = int(sys.argv[1]) if len(sys.argv) > 1 else 3000000, int(sys.argv[2]) if len(sys.argv) > 2 else 500
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(os.cpu_count()) as pool:
        far_walk, token_run = build('far_walk', folder), build('token_run', folder)
        for state, steps in zip('AB', pool.map(lambda state: same_steps(far_walk, token_run, state), 'AB')):
            print(f'run of state {state}: the same {steps:,} steps as far_walk.cpp', flush=True)
        print(f'{many:,} random words:', dict(Counter(pool.map(lambda seed: halts(far_walk, token_run, folder, seed), range(FIRST, FIRST + many)))), flush=True)
        for state, run in zip('AB', pool.map(lambda state: subprocess.run([token_run, state, str(tokens)], capture_output=True, text=True), 'AB')):
            rests = [line.split() for line in run.stderr.splitlines() if line.startswith('rest')]
            print(f'run of state {state}: {run.stdout.strip()}; long rests end at', ', '.join(f'{int(r[4]):,}' for r in rests))


if __name__ == '__main__':
    main()
