"""The runs of the six machines, 2^K round trips of the head at a time (c/longend.cpp).

usage (from the repository root):
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/longend.py check [K]     # against the machines (default 14)
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/longend.py run K [I]     # 2^K more round trips of machine I (or all)
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/longend.py coin K SEED   # random bits instead of the bulk's

A run is started from the machine itself, simulated step by step to round trip 200 or a little later: `state` writes the tape there
as (word, tail) as explained in c/longend.cpp.  `check` compares the whole tape after 2^K more round trips, letter by letter (a hash
of the word, and the tail), with the tape of the machine simulated step by step (c/tapeat.c); K = 14 is about 3.2*10^9 steps, K = 15
about 1.3*10^10.
"""
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from endlayer import HERE, MACHINES, MIRROR, bulk_image, fmt, regular, toks  # noqa: E402

C = os.path.join(HERE, '..', 'c')
# the two tables differ on the tail `1 3_0 2_0 1$`: image `5 3_0 1 2$` for table 0, `8 1 2$` for table 1
TABLE = [0, 1, 0, 1, 1, 0]


def build(tmp):
    subprocess.run(['g++', '-O3', '-march=native', '-std=c++17', '-w', '-o', f'{tmp}/longend', f'{C}/longend.cpp', '-lpthread'],
                   check=True)
    subprocess.run(['cc', '-O3', '-o', f'{tmp}/tapeat', f'{C}/tapeat.c'], check=True)


def tape(tmp, machine, trip):
    """The step of the given return to the left end, and the tokens of the tape there."""
    r = subprocess.run([f'{tmp}/tapeat', machine, '1' if machine in MIRROR else '0', str(trip)], capture_output=True, text=True,
                       check=True)
    step, cells = r.stdout.split()
    return int(step), toks(cells.lstrip('0'))


def state(t):
    """(v, tail) of the tokens of a tape: a letter s stands in front, so the first group is in a second slot."""
    assert regular(t[0])
    v, i = [0] * ((t[0][0] + 1) // 2), 1
    _, end = bulk_image(t, 1)
    while i < end:
        v += [1] * ((t[i][0] + 1) // 2) + [0] * ((t[i + 1][0] + 1) // 2)
        i += 2
    return v, t[i:]


def start(tmp, machine):
    n = 200
    while True:
        _, t = tape(tmp, machine, n)
        if all(regular(x) for x in t[:6]):
            v, tail = state(t)
            return n, [''.join(map(str, [1] + v)), fmt(tail), str(n)]
        n += 1


def word_hash(v):
    m, h = (1 << 64) - 1, len(v)
    for i in range(0, len(v), 64):
        h = ((h ^ sum(b << j for j, b in enumerate(v[i:i + 64]))) * 0xD6E8FEB86659FD93) & m
        h ^= h >> 32
    return h


def main(argv):
    cmd = argv[0] if argv else 'check'
    with tempfile.TemporaryDirectory() as tmp:
        build(tmp)

        def longend(*a):
            return subprocess.run([f'{tmp}/longend', *map(str, a)], capture_output=True, text=True, check=True).stdout

        if cmd == 'check':
            k = int(argv[1]) if len(argv) > 1 else 14
            for i, m in enumerate(MACHINES):
                n, st = start(tmp, m)
                got = longend('run', TABLE[i], k, *st).split('\n')[0]
                step, t = tape(tmp, m, n + 2 ** k)
                v, tail = state(t)
                v = [1] + v
                want = f'word {len(v)} letters, hash {word_hash(v):016x}, tail {fmt(tail)}'
                print(f'{m}: round trip {n + 2 ** k}, step {step}: {want}: ' + ('same' if got == want else f'DIFFERENT, {got}'), flush=True)
        elif cmd == 'run':
            for i, m in enumerate(MACHINES):
                if len(argv) < 3 or int(argv[2]) == i:
                    print(m, longend('long', TABLE[i], argv[1], *start(tmp, m)[1]), sep='\n', flush=True)
        elif cmd == 'coin':
            print(longend('coin', 0, argv[1], argv[2]))
        else:
            raise SystemExit(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
