"""word_recursion.py : the words that follow an exact rule from round to round (measured).

    python3 word_recursion.py            about 100 seconds

With T_k = a b a b a (c a)^k b a b a (pieces as in round_rule.py) and long enough runs in between, one round does

    T_k  ->  T_2 b^3 T_(5k-3) b^5 T_1  (k >= 1),      b^g  ->  b^(5g-10)        if all g are odd.

If the run behind T_k is even, its image is the same list with V_k = a b a b^(2k+1) a b a b a in place of T_k.

The machine starts from S b^N word b^G ... word b^G R, three or four equal words between the ends S and R at rest, and
c/follow.cpp gives its tape after one or more rounds.  The last word of a tape is not finished: later walls still have
to cross it.
"""
import os
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from round_rule import HERE, LEFT, RIGHT, cells, parse, show



def unit(k):
    return parse('a b a b a' + ' c a' * k + ' b a b a')


def sister(k):
    return parse(f'a b a b^{2 * k + 1} a b a b a')


def rule(units):
    """one round for a list of T_k (int k) and runs of b (tuple (g,))"""
    out = []
    for x in units:
        out += [(5 * x[0] - 10,)] if isinstance(x, tuple) else [2, (3,), 5 * x - 3, (5,), 1]
    return out


def runs(units, form=unit):
    return tuple(r for x in units for r in (((11, 0, x[0]),) if isinstance(x, tuple) else form(x)))


def units(tape):
    """the longest start of the tape that is a list of T_k and runs of b, both ends being a T_k"""
    out, word = [], []
    for x in tape:
        if x[0] == 11 and x[2] > 1:
            k = (len(word) - 9) // 2
            if k < 1 or tuple(word) != unit(k):
                break
            out += [k, (x[2],)]
            word = []
        else:
            word.append(x)
    return out[:-1]


def text(list_):
    return ' '.join(f'b^{x[0]}' if isinstance(x, tuple) else f'T{x}' for x in list_)


class Machine:
    def __init__(self, directory):
        for name in ('follow', 'returns'):
            subprocess.run(['g++', '-O2', '-o', os.path.join(directory, name), os.path.join(HERE, '..', 'c', name + '.cpp')],
                           check=True)
        self.directory = directory

    def follow(self, tape, stops):
        """the runs of the tape at the given visits"""
        state, first, _ = LEFT['L1']
        out = subprocess.run([os.path.join(self.directory, 'follow')], capture_output=True, text=True, timeout=300,
                             input=' '.join(map(str, stops)) + f'\n{state} {first} ' + ' '.join('%d:%d:%d' % x for x in tape)
                             + '\n').stdout
        return [tuple(tuple(map(int, x.split(':'))) for x in line.split()) for line in out.splitlines()]

    def round(self, words, gap, n=100, rounds=(1,)):
        """the tapes after the given rounds, for a list of words `gap` apart (one number, or one for each word)"""
        gaps = [gap] * len(words) if isinstance(gap, int) else gap
        tape = parse(LEFT['L1'][2]) + ((11, 0, n),)
        for word, g in zip(words, gaps):
            tape += tuple(word) + ((11, 0, g),)
        tape += parse(RIGHT['R1'], end=True)
        now = cells(tape) * 3 / 22                              # the visit at which a run from one point is so long
        written = now - sum(gaps) - sum(map(cells, words[1:])) / 11     # and the first word was written
        return self.follow(tape, [int(2.8 * 5 ** k * written - now) for k in rounds])       # before its image is eaten

    def tapes(self, word, gap, n, rounds, copies=3):
        return self.round([word] * copies, gap, n, rounds)


def behind(tape):
    """the words of a tape without the ends and the long runs next to them"""
    first = next(i for i, x in enumerate(tape) if x[0] == 11)
    return tape[first + 1:-2]


def main():
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(4) as pool:
        machine = Machine(directory)
        print('1. One round for T_k with a run of g behind it: is the image the list of the rule?')
        good, bad = Counter(), []
        cases = [(k, 150 + 20 * k + more) for k in (1, 2, 3, 4, 5, 6, 7, 8, 12, 20) for more in range(4)]
        for (k, gap), (tape,) in zip(cases, pool.map(lambda c: machine.tapes(unit(c[0]), c[1], 100, [1]), cases)):
            odd = gap % 2 == 1
            want = runs(rule([k]), unit if odd else sister)
            if behind(tape)[:len(want)] == want:
                good[odd] += 1
            else:
                bad.append((k, gap))
            if odd:
                next_run = behind(tape)[len(want)][2]
                good['run'] += next_run == 5 * gap - 10
        print(f'   g odd, list of T_k: {good[True]} of {len(cases) // 2}, next run 5g - 10: {good["run"]};'
              f' g even, list of V_k: {good[False]} of {len(cases) // 2}; others: {bad}')

        print('2. Several rounds: the list after round 1, then the rule against the machine')
        jobs = [('a b a b a', 101, 60, 3), ('a', 101, 60, 3), ('c b c b c', 101, 60, 3), ('a b a b a b a', 101, 60, 3),
                ('a b a b a', 41, 30, 4)]
        for (name, gap, _, _), tapes in zip(jobs, pool.map(
                lambda j: machine.tapes(parse(j[0]), j[1], j[2], range(1, j[3] + 1), copies=4), jobs)):
            now = units(behind(tapes[0]))
            print(f'   four words {name}, {gap} apart: {text(now)}')
            for number, tape in enumerate(tapes[1:], 2):
                now = rule(now)
                body, want = behind(tape), runs(now)
                same = next((i for i, (x, y) in enumerate(zip(body, want)) if x != y), min(len(body), len(want)))
                print(f'      round {number}: {same} of {len(want)} pieces agree (the tape has {len(body)})')

        print('3. The words of the real tapes (b = 41, simplest tapes of rounds 3 and 4)')
        words = Counter()
        real = pool.map(lambda a: subprocess.run([os.path.join(directory, 'returns'), '41', '1e13', str(a)],
                                                 capture_output=True, text=True).stdout, (7125, 34244))
        for out in real:
            word = []
            for x in [tuple(map(int, line.split())) for line in out.splitlines()][3:-1]:
                if x[0] == 11 and x[2] >= 12:
                    if word:
                        words[tuple(word)] += 1
                    word = []
                else:
                    word.append(x)
        print(f'   {sum(words.values())} words, {len(words)} different; with a T_k in them: '
              f'{sum(" a b a b a c a" in " " + show(w) for w in words)}')
        test = [w for w in words if len(w) <= 30 and not any(x[1] == 1 for x in w)]

        def joins(word):
            tape, = machine.tapes(word, 151, 100, [1], copies=4)
            return any(isinstance(x, tuple) and x[0] > 300 for x in units(behind(tape)))    # the image of a whole word

        found = [w for w, j in zip(test, pool.map(joins, test)) if j]
        print(f'   of {len(test)} words of at most 30 runs, four copies give a list of T_k after one round: '
              f'{len(found)} words, {sum(words[w] for w in found)} of {sum(words[w] for w in test)} occurrences')
        for w in sorted(found, key=lambda w: -words[w]):
            print(f'      {words[w]:3}  {show(w)}')
        print('   and the commonest that do not:')
        for w in sorted((w for w in test if w not in found), key=lambda w: -words[w])[:5]:
            print(f'      {words[w]:3}  {show(w)}')


if __name__ == '__main__':
    main()
