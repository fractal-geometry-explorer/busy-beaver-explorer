"""Do tapes of the counter's shape halt when the counter ends?  Runs c/ends.c on three sets of starts, 4 at a time.

Every start is a round start of lean/EpochsProof.lean (epoch_needs_end): B on a 0 with blank tape on its left, then blocks of
1s of odd length with single 0s between them, and a last block of even length at least 4.

usage: python3 py/ends.py small    every word 1^7, then 1 to 5 blocks of 1, 3, 5 or 7, then a last block of 4 to 10 (10^6 steps)
       python3 py/ends.py random   1,600 words of 1^7, 1^1, 2 to 12 random blocks and a last block of 4 to 12 (10^7 steps)
       python3 py/ends.py near     the machine's own tape at step 60,129 with one block longer or shorter by 2 (3*10^8 steps;
                                   its counter ends at step 193,765,310)
"""
import collections
import concurrent.futures
import itertools
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TABLE = '1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF'


def word(blocks):
    return '0' + '0'.join('1' * b for b in blocks)


def own(steps):
    """The blocks of the run from blank tape at `steps`, a round start."""
    rule = [[TABLE.split('_')[q][3 * b:3 * b + 3] for b in (0, 1)] for q in range(6)]
    tape, p, q = collections.defaultdict(int), 0, 0
    for _ in range(steps):
        w, d, n = rule[q][tape[p]]
        tape[p] = int(w)
        p += 1 if d == 'R' else -1
        q = 'ABCDEF'.index(n)
    ones = [i for i in tape if tape[i]]
    assert q == 1 and p == min(ones) - 1
    return [len(b) for b in ''.join(str(tape[i]) for i in range(p + 1, max(ones) + 1)).split('0')]


def starts(kind):
    if kind == 'small':
        return [[7, *m, e] for k in range(1, 6) for m in itertools.product((1, 3, 5, 7), repeat=k) for e in (4, 6, 8, 10)], 1e6
    if kind == 'random':
        rnd = random.Random(1)
        return [[7, 1] + [rnd.choice((1, 1, 1, 3, 3, 5, 7, 9)) for _ in range(rnd.randint(2, 12))] + [rnd.choice((4, 6, 8, 10, 12))]
                for _ in range(1600)], 1e7
    base = own(60129)
    assert all(b % 2 for b in base[:-1]) and base[-1] % 2 == 0
    return [base] + [base[:i] + [base[i] + d] + base[i + 1:] for i in range(len(base)) for d in (-2, 2) if base[i] + d > 0], 3e8


def main(kind):
    words, steps = starts(kind)
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, 'ends')
        subprocess.run(['gcc', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'ends.c')], check=True)
        parts = [words[k::32] for k in range(32)]

        def go(part):
            text = ''.join(word(w) + '\n' for w in part)
            return subprocess.run([exe, str(steps)], input=text, capture_output=True, text=True, check=True).stdout.split('\n')[:-1]
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            found = [(w, line.split()) for part, out in zip(parts, pool.map(go, parts)) for w, line in zip(part, out)]
    assert len(found) == len(words)
    halts = sorted((int(r[1]), w) for w, r in found if r[0] == 'HALT')
    odd, even = sum(int(r[2]) for _, r in found), sum(int(r[3]) for _, r in found)
    print('%s: %d starts, %d halt, %d ran off the array; gaps 3 to 63: %d odd, %d even (in %d starts)' % (
        kind, len(words), len(halts), sum(r[0] == 'EDGE' for _, r in found), odd, even, sum(int(r[3]) > 0 for _, r in found)))
    decade = collections.Counter(len(str(s)) - 1 for s, _ in halts)
    print('halts by decade of steps:', ', '.join('10^%d: %d' % x for x in sorted(decade.items())))
    if kind == 'near':
        print('the unchanged tape:', ' '.join(next(r for w, r in found if w == words[0])))
    for s, w in halts[:6]:
        print('  halts after %d steps:' % s, ' '.join(map(str, w)))


if __name__ == '__main__':
    if len(sys.argv) != 2 or sys.argv[1] not in ('small', 'random', 'near'):
        sys.exit(__doc__)
    main(sys.argv[1])
