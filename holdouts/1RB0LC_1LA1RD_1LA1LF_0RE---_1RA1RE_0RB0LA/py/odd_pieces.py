"""odd_pieces.py : the only way to a halt, in the runs from blank tape and on random rows (lean/HaltingRow.lean).

    python3 odd_pieces.py           about 45 seconds
    python3 odd_pieces.py 40000     about 2 minutes;  100000 takes about 8

The rules for a visit (trip_rules.py, proved in lean/Trip.lean) have an answer for every row of tokens and walls that is long enough, but for one case:
a bad meeting right in front of a wall G, H or J, which an earlier bad meeting has left.  So a visit can halt only there or later.
What comes of it is often an odd piece: cells that can not be read as tokens and walls.  The kinds have names (lean/LongToken.lean):
    long = (01)^(3w+3) 0, a token that is one pair too long;  twice = 010 110 110 10 (10)^(3w);  thrice = 010 110 110 110.
1. The odd pieces in the two runs away from the right end: when they come up, for how many visits they last, and what is there afterwards,
   and of which kinds the rows with an odd piece are, `other` if they are not made of tokens, walls and these three.
2. One wall in front of random tokens (c/odd_pieces.cpp): how many odd pieces, and how many halts.
"""
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor

from group_meetings import show
from groups import STARTS, Tape
from right_end import text
from trip_rules import token

HERE = os.path.dirname(os.path.abspath(__file__))
ROWS, SEEDS = 60000, (2, 3, 4, 5)


def odd(row):
    """`U ?0` is the wall J 0"""
    return any(not token(x) and x[0] == '?' and not (x[1] == '0' and i and row[i - 1] == ('U', 0)) for i, x in enumerate(row))


KINDS = {'long': '(?:010101)+0', 'twice': '01011011010(?:101010)*', 'thrice': '010110110110'}
GOOD = ['(?:010101)*01010', '010110(?:010101)*0', '01011010(?:101010)*', '010110110', '010110', '0100(?:101010)*']


def kind(row):
    """the one odd piece in the row"""
    cells = ''.join(x[1] if not token(x) and x[0] == '?' else text([x, ('?', '1')])[:-1] for x in row)
    good = '(?:' + '|'.join(GOOD) + ')*'
    return next((name for name, odd_piece in KINDS.items() if re.fullmatch(good + odd_piece + good, cells)), 'other')


class Watched(Tape):
    def __init__(self, tokens):
        super().__init__(tokens)
        self.taken, self.found, self.kinds = 0, [], Counter()

    def more(self, i):
        g = self.groups[i]
        h = self.groups[i + 1] if i + 1 < len(self.groups) else None
        meets = i and h and not g.owed
        done = super().more(i)
        if meets and not getattr(g, 'event', None):         # the two groups are one from now on
            g.event = getattr(h, 'event', None)
        return done

    def visit(self, i, times):
        g = self.groups[i]
        while times and i < len(self.groups) and self.groups[i] is g:
            super().visit(i, 1)
            times -= 1
            here = i < len(self.groups) and self.groups[i] is g
            event = getattr(g, 'event', None)
            if here and not g.end and odd(g.walls):
                self.kinds[kind(g.walls + g.tokens[:1])] += 1
                if event:
                    event['visits'] += 1
                else:
                    g.event = {'taken': self.taken, 'visits': 1, 'walls': show(g.walls), 'then': 'still there'}
                    self.found.append(g.event)
            elif event:
                event['then'] = 'at the right end' if here and g.end else 'then ' + show(g.walls) if here else 'gone'
                g.event = None
        if times:
            self.groups[i - 1].owed += times


def run(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    tape = Watched(row[:-1])
    for tape.taken in range(n):
        j, _ = tape.step(j)
    return name, tape.found, tape.kinds


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    with ProcessPoolExecutor() as pool:
        for name, found, kinds in pool.map(run, [(name, n) for name in STARTS]):
            print(f'{name}: {n} tokens taken, {len(found)} odd pieces; visits they last:', dict(sorted(Counter(x['visits'] for x in found).items())))
            print('  rows with an odd piece, by kind:', dict(kinds))
            for x in found:
                print(f"  token {x['taken']}: {x['walls']}; {x['visits']} visits, {x['then']}")
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor() as pool:
        exe = os.path.join(directory, 'odd_pieces')
        subprocess.run(['g++', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'odd_pieces.cpp')], check=True)
        for out in pool.map(lambda seed: subprocess.run([exe, str(ROWS), str(seed)], check=True, capture_output=True, text=True).stdout, SEEDS):
            print(out, end='')


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
