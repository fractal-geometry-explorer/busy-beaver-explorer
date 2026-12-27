"""ladder_births.py : where do the ladders at the left end (ladders.py) begin, and what sets their length?

    python3 ladder_births.py                about 3 minutes: 13,000,000 tokens of the run of state A, stuck walls in 5,000,000;
                                            token_run B 62000000 stuck  takes 13 minutes

1. Stuck walls.  With these cells at the left and tokens behind them, a visit turns back before it comes to the rest of the tape.
   Is each token 1 changed to a 2 so, and each pair 0 2 to a pair 3 1, and how far does the head go in one round?
2. Test tapes with such walls, and with other walls sent behind them after so many tokens 1: how long are they stuck, and how long is the ladder with number 2?
3. Test tapes where a ladder gives a series of K single walls at the right end that find the tokens 1 0 0 and the end 01011: how long is the next ladder?
   What do four visits after such an arrival leave there?
4. The run: which walls are stuck LONG visits or more, and which ladders with number 2 are that long?  For the series of 3, does the left end send 3 K walls
   (at most SLACK more or less) in one bunch soon after, and how often would it by chance, with the places moved?
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

from ladders import alike, read, steps
from token_run import build

WRITE = (1, 0), (1, 1), (1, 1), (0, 0), (1, 1), (0, 0)
MOVE = (1, -1), (-1, 1), (-1, -1), (1, 0), (1, 1), (1, -1)
NEXT = (1, 2), (0, 3), (0, 5), (4, 0), (0, 4), (1, 0)
SLACK, APART = 6, 12
STUCK = ('0101010101010', (1,), (2,)), ('0101010101010101010', (0, 2), (3, 1))
# tokens before the gap, tokens behind it
GAPS = ([1] * 4 + [2] + [1] * 6 + [0, 0] + [1] * 5 + [0, 2] + [1] * 330 + [2, 1, 1], [1, 0] + [1] * 40 + [1, 2, 2, 1, 2]),
# tokens before the ladder, behind it, and tokens 1 at the end for 40 pairs
SERIES = (([1, 0, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 0, 2, 1, 2, 2], [1, 0], 405),
          ([2, 1, 1, 1, 1, 0, 1, 2, 1, 2, 0, 1, 2, 2, 0, 1, 1, 1, 1, 1], [1, 0], 326),
          ([2, 1, 1, 2, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 0, 2, 0, 2, 1], [2, 1, 2, 0, 2, 0, 0, 0, 1, 1], 412))
KIND = '010110 1 0 0 01011'


def cells(tokens):
    return ''.join('01' * (3 * x + 2) + '0' for x in tokens)


def visit(word):
    """one visit from the left: the tokens handed out, what stays, and how many of its cells the head has seen; None if it goes further"""
    tape, p, state, seen = [0, 1, 1] + [int(x) for x in word], 3, 0, 3
    while p >= 0:
        if p >= len(tape):
            return None
        seen, x = max(seen, p + 1), tape[p]
        assert state != 3 or not x, 'halt'
        tape[p] = WRITE[state][x]
        p += MOVE[state][x]
        state = NEXT[state][x]
    assert not state
    out, word = [], '010' + ''.join(map(str, tape))
    while True:
        k = 0
        while word.startswith('01', 2 * k):
            k += 1
        if k % 3 != 2 or not word.startswith('0010', 2 * k):
            return out, word, seen - 3
        out.append(k // 3)
        word = word[2 * k + 1:]


def stuck_round(walls, taken, given):
    """cells seen in one round, which must give back the same walls behind the new tokens"""
    word, out, seen, behind = walls + cells(taken), [], 0, cells([1])
    for _ in taken:
        tokens, word, far = visit(word + behind)
        assert word.endswith(behind)
        word = word[:-len(behind)]
        out += tokens
        seen = max(seen, far)
    assert tuple(out) == given and word == walls, (walls, out, word)
    return seen


def program_on(program, folder, tokens, many, what):
    name = os.path.join(folder, f'{what}{len(tokens)}')
    with open(name, 'w') as f:
        f.write(' '.join(map(str, tokens)))
    return steps(program, name, many) if what == 'steps' else stuck(program, name, many) if what == 'stuck' else read(program, name, many)[0]


def stuck(program, start, many):
    """(token at which they were sent, the same for the walls behind them, visits) of the walls that are stuck for long"""
    lines = subprocess.run([program, start, str(many), 'stuck'], capture_output=True, text=True, check=True).stdout.splitlines()[:-1]
    return [tuple(map(int, line.split()[:3])) for line in lines]


def longest(found, number):
    return max(often for j, z, often in found if j == number and z == 1)


def gaps(program, folder):
    for before, behind in GAPS:
        for more in (0, 6, 10, 20, 40, 60, 100):
            tape = before + [1] * (2 + more) + behind
            many = 8 * len(tape)
            (sent, sent_behind, visits), = program_on(program, folder, tape, many, 'stuck')
            print(f'  walls {sent_behind - sent} tokens behind them: stuck for {visits} visits, ladder of',
                  longest(program_on(program, folder, tape, many, 'steps'), 2))


def next_ladders(program, folder):
    for before, behind, ones in SERIES:
        result = []
        for pairs in (40, 60, 80, 120):
            row = before + [2] + [1, 2] * pairs + [0] + behind
            tape = row + [1] * (ones + 6 * (pairs - 40))
            many = 5 * len(tape)
            K = max(n for _, _, n, _ in alike([a for a in program_on(program, folder, tape, many, 'arrivals') if a[2] == KIND]))
            taken, lengths = 0, []
            for j, z, often in program_on(program, folder, tape, many, 'steps'):
                if taken > len(row) and j == 1 == z:
                    lengths.append(often)
                taken += often
            result.append((K, max(lengths), max(lengths) - 3 * K))
        print('  K, ladder, ladder - 3 K:', *result)


def bunches(found):
    """(tokens taken before it, walls sent, longest ladder) of steps with numbers > 0 that are at most APART tokens apart"""
    taken, rows, last = 0, [], -APART - 1
    for j, z, often in found:
        if j:
            if taken - last > APART:
                rows.append([taken, 0, 0])
            rows[-1][1] += j * often
            if z == 1:
                rows[-1][2] = max(rows[-1][2], often)
            last = taken + often
        taken += often
    return rows


def made(series, rows, moved=0):
    """the series with the bunch of about 3 K walls"""
    pairs = []
    for at, _, K, _ in series:
        at += moved
        fits = [row for row in rows if at < row[0] < at + max(9000, at // 250) and abs(row[1] - 3 * K) <= SLACK]
        if fits:
            pairs.append((K, *fits[0]))
    return pairs


def main():
    far, near = 13000000, 5000000
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(3) as pool:
        program = build('token_run', folder)
        jobs = pool.submit(steps, program, 'A', far), pool.submit(read, program, 'A', far), pool.submit(stuck, program, 'A', near)
        for walls, taken, given in STUCK:
            print('walls', walls, 'change', taken, 'to', given, 'and stay as they are; cells seen:', stuck_round(walls, taken, given))
        print('test tapes with stuck walls:')
        gaps(program, folder)
        word, left = '010110' + cells([1, 0, 0]) + '01011' + '0' * 100, []
        for _ in range(4):
            out, word, _ = visit(word)
            left += out
        print('test tapes with a series; four visits after an arrival leave the tokens', *left, 'and', word.rstrip('0'))
        next_ladders(program, folder)
        found, (arrivals, _), walls = (job.result() for job in jobs)
    print(f'run of state A: walls stuck for long, in {near:,} tokens:', walls)
    taken, twos = 0, []
    for j, z, often in found:
        if j > 1 and z == 1 and often >= 25 and taken > 1000:
            twos.append((taken, j, often))
        taken += often
    print(f'ladders with a number above 1 in {far:,} tokens:', twos)
    rows, series = bunches(found), [s for s in alike(arrivals, 15) if arrivals[s[3]][2] == KIND and arrivals[s[3]][1] == 4 and s[0] < far - 50000]
    good = made(series, rows)
    print(f'{len(series)} series of 15 or more such walls, {len(good)} with a bunch of 3 K walls soon after; moved:',
          *(len(made(series, rows, m)) for m in (-200000, -100000, 100000, 200000)))
    print('(K, tokens taken, walls sent, longest ladder):', good)


if __name__ == '__main__':
    main()
