"""same_tape.py : is the tape at the end of a round the same for every number b of copies, up to one gap?

    python3 same_tape.py [ROUND...]          rounds 2 to 4 about 1 minute; round 5 about 6 minutes

For each round the tapes of X(0, M, b) are taken from c/returns.cpp at the arrival (p b + q) at the left end, and
compared as runs of equal pieces: they must agree in every run but the last long gap, which must be s b - t pieces long.
Rounds two to four are proved in lean/RoundsFour.lean for b = 41, b = 66 and b >= 240; round five is only measured here.
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
# round: (p, q), (s, t), values of b
ROUNDS = {2: ((36, 1275), (25, 1010), (41, 53, 66, 90, 120)),
          3: ((186, 4569), (125, 5113), (41, 42, 53, 66, 90)),
          4: ((936, -1776), (625, 23515), (38, 39, 40, 41, 53, 66)),
          5: ((4686, 10722), (3125, 88914), (38, 39, 40, 41, 53, 66))}


def tape(exe, b, arrival):
    out = subprocess.run([exe, str(b), '1e15', str(arrival)], capture_output=True, text=True, check=True).stdout
    return [tuple(map(int, line.split())) for line in out.splitlines()]


def main():
    rounds = [int(x) for x in sys.argv[1:]] or [2, 3, 4]
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(3) as pool:
        exe = os.path.join(d, 'returns')
        subprocess.run(['g++', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'returns.cpp')], check=True)
        for k in rounds:
            (p, q), (s, t), bs = ROUNDS[k]
            tapes = list(pool.map(lambda b: tape(exe, b, p * b + q), bs))
            first, same = tapes[0], []
            for b, x in zip(bs, tapes):
                differ = [i for i, (m, n) in enumerate(zip(first, x)) if m != n]
                gap = max(i for i, m in enumerate(x) if m[0] == 11 and m[2] >= 12)
                same.append(len(x) == len(first) and set(differ) <= {gap} and x[gap][2] == s * b - t)
            print(f'round {k}: {len(first)} runs of pieces, gap {s} b - {t}; same tape for b =',
                  ', '.join(str(b) for b, ok in zip(bs, same) if ok), '; not for:',
                  ', '.join(str(b) for b, ok in zip(bs, same) if not ok) or 'none', flush=True)


if __name__ == '__main__':
    main()
