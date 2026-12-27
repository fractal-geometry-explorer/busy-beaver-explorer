"""bad_meetings.py : the bad meetings (one_wall.py) in the runs of X(0, M, b), b = 41 and 66 and others (measured).

    python3 bad_meetings.py            about 1 minute
    python3 bad_meetings.py 171000     more arrivals at the left end (default 30000), about 6 minutes

A bad meeting: a wall comes upon three charges -1 in a row, the first of them as the first of a pair.  c/meetings.cpp looks
for them at every arrival at the left end.
"""
import os
import random
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from difflib import SequenceMatcher

from charge_rule import word
from one_wall import HALTS, WALL, behind_wall, pairs
from round_rule import HERE, LEFT, RIGHT, parse
from word_recursion import Machine


def build(directory):
    exe = os.path.join(directory, 'meetings')
    subprocess.run(['g++', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'meetings.cpp')], check=True)
    return exe


def check(exe, pool):
    print('1. Does the program see the bad meetings of single walls with random words?')
    random.seed(4)
    jobs = [([random.choice((-1, -1, -1, -1, 0, 0, 1, 2, 3)) for _ in range(random.randint(3, 12))], random.randint(5, 13))
            for _ in range(3000)]

    def test(job):
        line, before = job
        whole = [0] * (before + 1) + line + [0] * 20
        want = pairs(list(whole), 0)
        state, first, front = LEFT['L1']
        tape = parse(front) + ((11, 0, 20),) + WALL + ((11, 0, before),) + word(line) + ((11, 0, 60),)
        tape += parse(RIGHT['R1'], end=True)
        out = subprocess.run([exe, 'tape', '40'], capture_output=True, text=True,
                             input=f'{state} {first} ' + ' '.join('%d:%d:%d' % x for x in tape) + '\n').stdout.splitlines()
        seen = [int(q) for q in out[0].split()[3:13]] if len(out) > 1 else None
        return want is not None, seen is not None, want is None or seen is None or seen == whole[want:want + 10]

    good = Counter(pool.map(test, jobs))
    print(f'   a bad meeting: seen {good[True, True, True]}, seen at another place {good[True, True, False]}, '
          f'not seen {good[True, False, True]}; none: false alarms {good[False, True, True]} of '
          f'{good[False, True, True] + good[False, False, True]}')



def meetings(exe, b, last):
    """(arrival, places up to the next wall or the end, w or e, charges); one that is seen at several arrivals because its
    last run still grows is listed once"""
    found, recent = [], []
    out = subprocess.run([exe, 'run', str(b), '1', str(last)], capture_output=True, text=True).stdout
    for line in out.splitlines()[:-1]:
        arrival, places, kind, *line = line.split()
        arrival, line = int(arrival), tuple(map(int, line))
        recent = [x for x in recent if arrival - x[0] <= 3]
        old = next((x for x in recent if x[1] == kind and all(p == q for p, q in zip(x[2], line))), None)
        if old:
            old[0] = arrival
        else:
            found.append((arrival, int(places), kind, line))
            recent.append([arrival, kind, line])
    return found


def main():
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(4) as pool:
        exe, machine = build(directory), Machine(directory)
        check(exe, pool)
        print(f'2. The runs up to arrival {last}')
        copies = (41, 66, 22, 30, 53, 90)
        runs = dict(zip(copies, pool.map(lambda b: meetings(exe, b, last), copies)))
        edges = [0, 1250, 2500, 5000, 10000, 20000, 40000, 80000, 160000, 320000]
        print('   b    bad meetings between arrivals 0, 1250, 2500, 5000, 10000, ...')
        for b, found in runs.items():
            print(f'   {b}   {[sum(lo <= x[0] < hi for x in found) for lo, hi in zip(edges, edges[1:]) if lo < last]}, '
                  f'the last one at {found[-1][0]}; {sum(x[2] == "e" for x in found)} with no other wall in front')
        first = [x[3] for x in runs[41]]
        for b in copies[1:]:
            other = [x[3] for x in runs[b]]
            some = min(len(first), len(other))
            match = SequenceMatcher(None, first[:some + 30], other[:some + 30], autojunk=False).get_matching_blocks()
            same = min(some, sum(x.size for x in match))
            print(f'   the first {some} for b = 41 and b = {b}: {same} are the same words in the same order')
        lines = [x[3] for b in (41, 66) for x in runs[b]]
        largest = sorted(Counter(map(max, lines)).items())
        print(f'   b = 41 and 66: {len(lines)} in all, {len(set(lines))} different; largest charge in front, how often: {largest}')
        common = Counter(next((i for i, (p, q) in enumerate(zip(x, HALTS)) if p != q), len(x)) for x in lines)
        print(f'   places in common with the start of the word that halts ({len(HALTS)} places): {sorted(common.items())}')
        print('3. Random words of 40 places that start with three charges -1: does one wall halt?')
        charges = [q for x in lines for q in x[3:]]
        kinds = (('charges -1 to 2', range(-1, 3)), ('charges -1 to 5', range(-1, 6)), ('charges as in the runs', charges))
        for name, letters in kinds:
            letters = list(letters)
            words = [[-1] * 3 + [random.choice(letters) for _ in range(37)] for _ in range(3000)]
            print(f'   {name}: {sum(pool.map(lambda w: halts(machine, w), words))} of {len(words)}')


def halts(machine, line):
    try:
        behind_wall(machine, line)
    except ValueError:                          # follow.cpp says "halted"
        return True
    return False


if __name__ == '__main__':
    main()
