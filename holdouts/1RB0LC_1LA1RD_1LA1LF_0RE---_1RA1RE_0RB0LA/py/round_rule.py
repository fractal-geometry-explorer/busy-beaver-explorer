"""round_rule.py : how the list of tokens of one round comes from the list of the round before (measured).

    python3 round_rule.py            all tables, about 1 minute

A word is put on an otherwise empty tape, S t_5^N word t_5^M R, with S and R the two ends at rest, and c/wordmap.cpp runs
until both ends are at rest again.  Pieces of the tape: a = t_2, b = t_5, c = t_8, d = t_11, <n> = n alternating cells,
' = cut between two 1s (a wall).
"""
import os
import subprocess
import tempfile
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
LETTER = {'a': 5, 'b': 11, 'c': 17, 'd': 23}
NAME = {n: c for c, n in LETTER.items()}
LEFT = {'L1': (0, '11', "<1>'^2 <2>"), 'L2': (0, '11', "<1>'^2 <20> b a^4")}
RIGHT = {'R1': '<4>', 'R2': '<9> <3>'}
LONG = 60


def parse(text, end=False):
    out = []
    for w in text.split():
        w, _, n = w.partition('^')
        cut = w.endswith("'")
        w = w.rstrip("'")
        out.append((LETTER.get(w) or int(w[1:-1]), int(cut), int(n or 1)))
    if end:
        out[-1] = (out[-1][0], 2, 1)
    return tuple(out)


def show(word):
    return ' '.join(NAME.get(l, f'<{l}>') + "'" * (c == 1) + (f'^{n}' if n > 1 else '') for l, c, n in word) or '(nothing)'


def cells(word):
    return sum(l * n for l, _, n in word)


class Map:
    def __init__(self):
        exe = os.path.join(tempfile.mkdtemp(), 'wordmap')
        subprocess.run(['g++', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'wordmap.cpp')], check=True)
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)

    def __call__(self, word, left='L1', right='R1', n=400, m=700):
        """(new word, left state, right state, c) with c: the new word ends at visit 5 t + c (while the left
        end is in L1: L2 also makes short trips, which count as visits); None if no rest is seen"""
        state, first, front = LEFT[left]
        size = cells(word) // 11
        n, m = n + 2 * size, m + 3 * size
        tail = parse(RIGHT[right], end=True)
        runs = parse(front) + ((11, 0, n),) + tuple(word) + ((11, 0, m),) + tail
        self.p.stdin.write(f'{state} {first} {LONG} ' + ' '.join('%d:%d:%d' % x for x in runs) + '\n')
        answer = self.p.stdout.readline().strip()
        if '|' not in answer:
            return None
        start, l, r, counts, middle = answer.split('|')
        l, r, middle = (tuple(tuple(map(int, x.split(':'))) for x in side.split()) for side in (l, r, middle))
        names = {parse(w): k for k, (_, _, w) in LEFT.items()}, {parse(w, end=True): k for k, w in RIGHT.items()}
        _, last, arrivals = map(int, counts.split())
        # t: visit at which the end of the word was written, if left end and right end moved 7/3 and 5 cells a visit
        # from a common start; the new word was finished `last` visits before the end of the run
        t = (cells(runs) * 3 / 22) - m
        c = arrivals + cells(runs) * 3 / 22 - last - 5 * t if last >= 0 else None
        return middle, names[0].get(l, show(l)), names[1].get(r, show(r)), c


def main():
    f = Map()
    words = ['a', 'a^2', 'c', 'd', 'a b a', 'a b a b a', '<29>', '<41>', 'a^3 c a c a^3', 'a^3 c a^3', 'a b a b^3 a b a',
             'c^2', 'c b^3 c b^3 c', 'c^2 b c b c', 'a b a b^5 a b a b a', 'a b a b a b^3 a b a b^3 a b a b a']
    print('1. One word alone: the new word, for each state of the ends before it')
    left, right, wrong, worst = set(), set(), 0, 0
    for w, l, r in product(words, LEFT, RIGHT):
        got = [f(parse(w), l, r, n, m) for n, m in ((400, 700), (401, 702), (402, 830), (650, 701))]
        if None in got or len({x[:3] for x in got}) > 1:
            wrong += 1
            print(f'  {w:36} {l} {r}  no fixed answer')
            continue
        cs = [x[3] for x in got if x[3] is not None]
        if cs and l == got[0][1] == 'L1':
            worst = max(worst, max(cs) - min(cs))
        left.add(got[0][1]); right.add(got[0][2])
        when = f'c = {sum(cs) / len(cs):5.1f}' if cs and l == got[0][1] == 'L1' else ' ' * 9
        print(f'  {w:36} {l} {r}  {got[0][1]} {got[0][2]}  {when}  {show(got[0][0])[:90]}')
    print(f'  states of the ends met: {sorted(left)} {sorted(right)}; no fixed answer: {wrong} of {len(words) * 4};'
          f' largest spread of c (left end in L1 before and after) over four pairs of run lengths: {worst:.1f}')

    print('2. The same word with other words 60 t_5 apart behind it: the new word of the first one')
    for w in ('a', 'a b a b a'):
        for behind in ([], ['a'], ['a'] * 2, ['a'] * 3, ['a'] * 4, ['c'], ['c'] * 2, ['d'], ['a^2'], ['a b a']):
            tape = parse(w)
            for v in behind:
                tape += ((11, 0, 60),) + parse(v)
            got = f(tape)
            new = got and got[0]
            stop = next((i for i, x in enumerate(new or ()) if x[0] == 11 and x[2] >= 100), None)
            print(f"  {w:10} behind it: {', '.join(behind) or 'nothing':16} {show(new[:stop]) if new else 'no rest'}")


if __name__ == '__main__':
    main()
