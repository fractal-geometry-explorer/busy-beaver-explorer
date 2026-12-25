"""Where may one lone piece (00, 11, 0000) stand in a row of whole units?  Runs onevisit for every place: unit before, gap, piece, gap behind.
Prints the places from which the next visit can halt, one line for each piece and unit before it: gap in front -> gaps behind.
Gaps 8 to 11 stand for that many cells and 4k more.
usage: python3 pieces.py ./onevisit LIMIT"""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

NAME = {0: '00', 3: '0000', 1: '11'}; UNIT = ['11100', '111..100', '..0000']


def halts(place):
    out = subprocess.run([sys.argv[1], sys.argv[2], *map(str, place)], capture_output=True, text=True, check=True).stdout
    return int(re.search(r'HALTS (\d+)', out)[1])


if __name__ == '__main__':
    todo = [(k, u, g, a) for k in NAME for u in range(3) for g in range(12) if g % 2 != (k == 1) for a in [*(x for x in range(12) if x % 2 == (k == 1)), 99]]
    with ThreadPoolExecutor(4) as pool: res = dict(zip(todo, pool.map(halts, todo)))
    print('limit', sys.argv[2], ': places', len(todo), ', from which a visit can halt', sum(map(bool, res.values())))
    for k in NAME:
        for u in range(3):
            bad = {}
            for (kk, uu, g, a), n in res.items():
                if (kk, uu) == (k, u) and n: bad.setdefault(g, []).append('end' if a == 99 else str(a) + ('+' if a > 7 else ''))
            print(' ', NAME[k].rjust(4), 'behind', UNIT[u].ljust(8), '; '.join('%d%s -> %s' % (g, '+' if g > 7 else '', ' '.join(b)) for g, b in bad.items()) or 'never')
