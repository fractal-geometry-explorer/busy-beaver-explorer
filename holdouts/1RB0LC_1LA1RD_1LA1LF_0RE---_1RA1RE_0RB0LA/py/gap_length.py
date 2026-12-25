"""gap_length.py : the one gap that depends on b, round by round, for many numbers b of copies.

    python3 gap_length.py [ROUND...]          rounds 1 to 3 about 1 minute; round 4 about 3 minutes; round 5 about 10

c/gaps.cpp follows the run of X(0, M, b) and lists the long gaps as the left end comes to them.  In each round one of them
ends at arrival p b + q; its length r b - s, when the last wall has left it, should be positive for every b from 24 on.
Measured only.  What is proved: lean/Walls.lean (how fast a wall crosses a gap while the left end eats it).
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
# round: (p, q), values of b
ROUNDS = {1: ((36, 279), (22, 23, 24, 25, 26, 30, 36, 41, 53, 66, 90)),
          2: ((186, -90), (22, 23, 24, 25, 26, 30, 36, 41, 53, 66, 90)),
          3: ((936, -4002), (22, 23, 24, 25, 26, 30, 36, 41)),
          4: ((4686, -27984), (23, 24, 25, 30, 36, 41)),
          5: ((23436, -156840), (24, 25, 26))}


def main():
    rounds = [int(x) for x in sys.argv[1:]] or [1, 2, 3]
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(4) as pool:
        exe = os.path.join(d, 'gaps')
        subprocess.run(['g++', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'gaps.cpp')], check=True)

        def length(b, end):
            out = subprocess.run([exe, str(b), str(end + 3)], capture_output=True, text=True, check=True).stdout
            found = [line.split() for line in out.splitlines() if line.startswith(f'{end} ')]
            return int(found[0][2]) if found else None

        for k in rounds:
            (p, q), bs = ROUNDS[k]
            found = list(pool.map(lambda b: length(b, p * b + q), bs))
            seen = [(b, n) for b, n in zip(bs, found) if n]
            slope = 5 ** (k + 1) / 3                       # pieces for each further copy
            zero = [b - n / slope for b, n in seen]
            print(f'round {k}: lengths', ', '.join(f'{n} (b = {b})' for b, n in seen), '; none for b =',
                  ', '.join(str(b) for b, n in zip(bs, found) if not n) or '-')
            print(f'   {slope:.2f} more for each copy; length 0 at b = {min(zero):.2f} to {max(zero):.2f}', flush=True)


if __name__ == '__main__':
    main()
