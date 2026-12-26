"""What happens when the 46-digit counter of 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE fills up (26 December 2026).

Sweep 0 starts at step 20,018,306 with the tape C>0 (01101)^728 W0; every sweep adds one word to the block.

usage: python3 overflow.py run         the run through the overflows to the point where the block changes
       python3 overflow.py test        the same program against plain simulation on walls with 2 to 9 digits (46 s)
"""
import concurrent.futures as cf
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import carry  # noqa: E402

TMP = os.path.join(tempfile.gettempdir(), 'overflow_1RB---_1LC0RF')


def build(name):
    os.makedirs(TMP, exist_ok=True)
    exe = os.path.join(TMP, name)
    subprocess.run(['g++', '-O2', '-w', '-o', exe, os.path.join(HERE, '../c', name + '.cpp')], check=True)
    return exe


def wall0():
    return next(carry.walls(3e7))[1]


def text(d):
    x = list(carry.SKEL)
    for k, j in enumerate(carry.FREE):
        x[j] = d[k]
    return ''.join(x)


def run():
    d = os.path.join(TMP, 'run')
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, 'W0.txt'), 'w') as f:
        f.write(wall0() + '\n')
    out = subprocess.run([build('overflow'), 'W0.txt', '1e5', '25', '60'], cwd=d, capture_output=True, text=True,
                         check=True).stdout
    print(out, end='')
    s, w = open(os.path.join(d, 'last.txt')).readline().split()
    print(f'in sweep {s} the block has {int(s) + 728} words and the wall {len(w)} cells')


def short_walls():
    w = wall0()
    for k in (2, 7, 8):
        yield w[:44 + 25 * k] + w[1194:]
    d, rnd = carry.digits(w), random.Random(3)
    for _ in range(24):
        for _ in range(rnd.randrange(20000)):
            carry.sweep(d)
        yield w[:44] + ''.join(map(text, d[:rnd.choice([4, 5, 6, 7, 8, 9])])) + w[1194:]


def test():
    fast, plain = build('overflow'), build('plainsweeps')

    def one(job):
        i, w = job
        d = os.path.join(TMP, f'test{i}')
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, 'W.txt'), 'w') as f:
            f.write(w + '\n')
        out = subprocess.run([fast, 'W.txt', '2e6', '25', '10'], cwd=d, capture_output=True, text=True).stdout
        if 'BLOCK LENGTH MATTERS' not in out:
            return 'not reached'
        s, w1 = open(os.path.join(d, 'last.txt')).readline().split()
        if int(s) > 30000:
            return 'too long'
        r = subprocess.run([plain, 'W.txt', '6e10'], cwd=d, capture_output=True, text=True).stdout.split()
        extra = len(r[1]) - len(w1)       # the line between block and wall may differ by whole words
        same = extra >= 0 and extra % 5 == 0 and r == [s, '01101' * (extra // 5) + w1]
        assert same, (i, s, r[0])
        return f'same sweep and same tape at the end: sweep {s}'

    with cf.ThreadPoolExecutor(4) as ex:
        res = list(ex.map(one, enumerate(short_walls())))
    good = [x for x in res if x.startswith('same')]
    print(*good, sep='\n')
    print(f'{len(good)} short walls agree with plain simulation, {res.count("too long")} end too late for it, '
          f'{res.count("not reached")} not finished by the fast program')


if __name__ == '__main__':
    {'run': run, 'test': test}[sys.argv[1]]()
