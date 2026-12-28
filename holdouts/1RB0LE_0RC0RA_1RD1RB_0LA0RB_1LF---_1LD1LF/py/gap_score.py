"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: is there a score of tapes that every generation keeps positive?

Only the groups of size 1 matter for the letters, so a tape is its list of gaps (see c/gap_beam.cpp). A score H gives a
weight to every word of ORDER neighbouring gaps. If for some mu > 0, d > 0 and every tape, up to a constant,
    H(tape written) >= mu H(tape read) + d (rounds)      and      gain of the tape written >= H(tape read) + d (rounds),
then H stays positive from generation to generation and the long unit is always fed. This script looks for H: a linear
program proposes the weights, a beam search (c/gap_beam.cpp) looks for tapes that break the two lines, and these are
added to the program. The beam starts at 500 states and doubles, up to WIDTH, whenever it breaks nothing. If the program ends without a solution, no score of this kind exists (up to the ends of the
pieces of tape, which are 3/4 ROUNDS rounds long). If the search finds no bad tape, that is no proof.

    g++ -O3 -march=native -std=c++17 -o ../c/gap_beam ../c/gap_beam.cpp
    python3 gap_score.py ORDER MU [WIDTH ROUNDS SECONDS]        (default 8000 400 550; needs numpy, scipy)
"""
import pathlib
import subprocess
import sys
import time

import numpy as np
from scipy.optimize import linprog

CLASSES = 6         # gaps 3, 4, 5, 6, 7, and 8 or more
TOKENS = 0, 0.15    # one beam search for each
LIMIT = 8           # largest weight
BEAM = pathlib.Path(__file__).parent.parent / 'c' / 'gap_beam'


class Search:
    def __init__(self, order, width, rounds):
        self.beams = [subprocess.Popen([BEAM, *map(str, (CLASSES, order, width, rounds, t))], text=True,
                                       stdin=subprocess.PIPE, stdout=subprocess.PIPE) for t in TOKENS]

    def worst(self, objectives):
        """For each objective (weights of gain, words read, words written) the least cost per round that was found, and
        all paths, as pairs of rounds and counts."""
        lines = [np.concatenate([[g], read, written]) for g, read, written in objectives]
        for beam in self.beams:
            for line in lines:
                beam.stdin.write(' '.join(map(repr, line.tolist())) + '\n')
            beam.stdin.flush()
        least, paths = [np.inf] * len(lines), []
        for beam in self.beams:
            for k, line in enumerate(lines):
                for _ in range(int(beam.stdout.readline())):
                    rounds, gain, *counts = map(int, beam.stdout.readline().split())
                    counts = np.array([gain / 2, *counts])
                    least[k] = min(least[k], line @ counts / rounds)
                    paths.append((rounds, counts))
        return least, paths


def main(order, mu, width=8000, rounds=400, seconds=550):
    size = CLASSES ** order + 1
    rows, bounds, score, margin, end = [], [], np.zeros(size), 1, time.time() + seconds
    zero, objective = np.zeros(size), np.append(np.zeros(size), -1)
    beam = 500
    search = Search(order, beam, rounds)
    while time.time() < end:
        least, paths = search.worst([(0, -mu * score, score), (1, -score, zero)])
        if score.any() and min(least) > 0.5 * margin:
            print(f'mu = {mu}: width {beam} breaks no line of this score (margins {least[0]:.4f}, {least[1]:.4f}):',
                  np.round(score, 3).tolist(), flush=True)
            if beam >= width:
                return
            beam *= 2
            search = Search(order, beam, rounds)
            continue
        for n, counts in paths:
            read, written = counts[1:size + 1], counts[size + 1:]
            for row, bound in ((mu * read - written) / n, 0), (read / n, counts[0] / n):
                rows.append(np.append(row, 1 + 0.3 * np.linalg.norm(row)))     # stay away from every known bad tape
                bounds.append(bound)
        lp = linprog(objective, A_ub=np.array(rows), b_ub=bounds, bounds=[(-LIMIT, LIMIT)] * size + [(None, 1)],
                     method='highs')
        score, margin = lp.x[:-1], lp.x[-1]
        if margin <= 0:
            print(f'no score on {order} neighbouring gaps for mu = {mu}: {len(rows) // 2} paths found with width up to',
                  f'{beam} rule out all; best margin {margin:.4f} per round')
            return
    print(f'mu = {mu}: not settled after {len(rows) // 2} paths (width {beam}); margin at most {margin:.4f} per round,',
          f'the last score is broken by {least[0]:.4f}, {least[1]:.4f}')


if __name__ == '__main__':
    main(int(sys.argv[1]), float(sys.argv[2]), *map(int, sys.argv[3:]))
