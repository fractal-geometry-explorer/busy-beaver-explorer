"""word_sister.py : where the words V_k come from and what they turn into (measured).

    python3 word_sister.py            about 1 minute

T_k = a b a b a (c a)^k b a b a and V_k = a b a b^(2k+1) a b a b a as in word_recursion.py, P_k and D the wall groups of
wall_table.py.  A tape starts as S b^N word b^G ... word b^G R, with S and R the ends at rest.
"""
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from round_rule import LEFT, RIGHT, cells, parse, show
from wall_table import CUT, D, Crossing, double, is_wall, split
from word_recursion import Machine, behind, sister, unit

ABA, U = parse('a b a'), parse('a b a b a')
FAR = 100       # in the experiments a run of so many b separates two words


def crossings(cross):
    print('1. One wall group through one word, 60 to 65 b apart')
    walls = [double(k) for k in range(14)] + [D]
    count = Counter()
    for k in range(1, 13):
        for wall in walls:
            for gap in range(60, 66):
                parity = 'odd' if gap % 2 else 'even'
                for name, word in (('T_k', unit(k)), ('V_k', sister(k))):
                    out = cross([wall, word], [gap])
                    new = {(unit(k), wall): 'T_k', (sister(k), wall): 'V_k'}.get(out, 'something else')
                    count[name, 'D' if wall == D else 'P_j', parity, new] += 1
    for (name, wall, parity, new), n in sorted(count.items()):
        print(f'   {name} met by {wall}, {parity} distance: {new} in {n} cases')
    small = [w for w in (ABA, U, parse('a')) for wall in walls for gap in range(60, 66) if cross([wall, w], [gap]) == (w, wall)]
    print(f'   a, a b a, a b a b a stay as they are in {len(small)} of {3 * 6 * len(walls)} cases')


def sent(machine, word, n):
    """the wall groups that a single word sends to the right, from left to right"""
    state, first, front = LEFT['L1']
    tape = parse(front) + ((11, 0, n),) + word + ((11, 0, 2000),) + parse(RIGHT['R1'], end=True)
    stop = int((11 * n + cells(word)) * 3 / 7 + 100)       # the left end moves 7/3 cells a visit
    walls = split(machine.follow(tape, [stop])[0], 1000)[0]
    first = next(i for i, x in enumerate(walls) if x[0] == 11 and x[2] > FAR)
    return walls[first + 1:]


def groups(machine):
    print('2. The wall groups that one word sends out')
    b = lambda n: ((11, 0, n),)
    good = Counter()
    for k in range(1, 9):
        for n in (100, 101):
            good['T_k: P_2 b^6 P_(5k-2) b^4 P_3'] += sent(machine, unit(k), n) == \
                double(2) + b(6) + double(5 * k - 2) + b(4) + double(3)
            good['V_k: P_3 b^(10k-4) D'] += sent(machine, sister(k), n) == double(3) + b(10 * k - 4) + D
    for name, n in good.items():
        print(f'   {name}: {n} of 16')
    print(f'   a b a: D, a b a b a: P_3: {all(sent(machine, w, n) == g for w, g in ((ABA, D), (U, double(3))) for n in (100, 101))}')


def words(tape):
    return [w for w in split(behind(tape), FAR) if w]


def mixtures(machine, pool):
    print('3. Words a b a b a with some words a b a between them, after one round')
    jobs = [(before, some, gap) for before in (3, 5) for some in range(6) for gap in (151, 152)]
    good = Counter()
    for (before, some, _), (tape,) in zip(jobs, pool.map(
            lambda j: machine.round([U] * j[0] + [ABA] * j[1] + [U] * 4, j[2]), jobs)):
        good[some > 0] += words(tape)[:before] == [sister(2) if some else unit(2)] * before
    print(f'   no a b a behind them: all words are T_2 on {good[False]} of 4 tapes; one to five: all are V_2 on {good[True]} of 20')
    for (tape,) in pool.map(lambda n: machine.round([U, ABA] + [U] * n, 151), (9, 16, 30)):
        got = words(tape)
        image = show(got[1])
        print(f'   one a b a, then many a b a b a: its image is {image[:image.index(" c a")]} (c a)^{image.count(" c a")}'
              f'{image[image.rindex(" c a") + 4:]}; T_2 behind it: {got[2:].count(unit(2))}, V_2 before it: {got[:1].count(sister(2))}')


def copies(machine, pool):
    print('4. Many copies of V_k after one round; r = number of words from here to the end of the old tape')
    head = '<29> b c^2 b^3 c b^3 c b^3 c b^2 c '
    jobs = (24, 25, 30, 31)
    for n, (tape,) in zip(jobs, pool.map(lambda n: machine.round([sister(1)] * n, 151), jobs)):
        got, same = words(tape), 0
        for r in range(n, 5, -6):
            block = [head + f'b^7 c b^{r - 3} a b a b a b a',
                     f'<29> b^2 c b c d <35> b^3 c <41> <29> b^2 d c^2 b^3 d b c b^10 c b c^2 b^{r - 4} a b a b a',
                     f'd c b d b^2 c b c^2 b^{r - 5} a b a b a', show(U), show(sister(1)), show(sister(2))]
            if [show(w) for w in got[:6]] != block:
                break
            got, same = got[6:], same + 1
        print(f'   V_1, {n} copies: the block of six words {same} times, down to r = {n - 6 * same + 6}')
    jobs = [(k, n) for k in (2, 3, 4) for n in (10 * k + 6, 10 * k + 9)]
    good = sum(show(words(tape)[0]) == head + f'b c^2 b^{10 * k - 6} c b^2 c b c^2 b^{n - 3} a b a b a'
               for (k, n), (tape,) in zip(jobs, pool.map(lambda j: machine.round([sister(j[0])] * j[1], 61), jobs)))
    print(f'   V_k, k = 2, 3, 4: the first word is the one of the README on {good} of {len(jobs)} tapes')


def real(cross, pool):
    print('5. The simplest tapes of rounds 3 and 4 for b = 41')
    for tape in pool.map(cross.tape, ((41, 7125), (41, 34244))):
        tokens = [w for w in split(tape, CUT)[1:-1] if w]
        having = [i for i, w in enumerate(tokens) if ABA in split(w, 2)]
        kinds = Counter(w for w in tokens if not is_wall(w))
        print(f'   {len(tokens)} words and wall groups, a piece a b a in {len(having)}, the last of them has '
              f'{len(tokens) - 1 - having[-1]} words behind it; V_1 to V_9: {sum(kinds[sister(k)] for k in range(1, 10))}, '
              f'T_1 to T_9: {sum(kinds[unit(k)] for k in range(1, 10))}')


def main():
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(4) as pool:
        machine, cross = Machine(directory), Crossing(directory)
        crossings(cross)
        groups(machine)
        mixtures(machine, pool)
        copies(machine, pool)
        real(cross, pool)


if __name__ == '__main__':
    main()
