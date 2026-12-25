"""wall_table.py : the kinds of walls on the tapes X(0, M, b) and what each word does to them (measured).

    python3 wall_table.py            about 1 minute

A wall is a cut between two 1s.  Groups of walls run to the right through the words, which drift to the left.  The
walls and words are taken from the tapes of b = 41 and 66 at the arrivals ARRIVALS; c/crossing.cpp sends one or more
groups through a word.  Pieces of the tape are written as in round_rule.py.
"""
import os
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from round_rule import HERE, LEFT, RIGHT, Map, cells, parse, show

ARRIVALS = (3000, 4000, 5000, 6500, 8000, 10000, 12000, 14000, 17000, 20000)
CUT = 12        # runs of so many t_5 separate two words on a tape
LONG = 30       # and in the experiments


def double(k):
    """the double wall P_k: b before it, k pairs a c inside, b behind it"""
    return parse("<4>' <2> b" + ' a c' * k + " <4>' <2> a")


D = parse("<4>' <2> b a c a c <4>' <2> <4>' <2> a^2 c a c a c <4>' <2> a")
WALLS = {'P0': double(0), 'P1': double(1), 'P2': double(2), 'P3': double(3), 'P4': double(4), 'D': D}
FRESH = [parse(w) for w in ('a^3 c a c a^3', 'a^3 c a c a c a^3', 'a^3 c a^3', 'c^3 a^4', '<29> b a^4 b^4 a^3 c a^3',
                            '<29> b a^4 b^2 a^3 c a^3', '<29> b a <29> a b a^3 c a^3')]


def is_wall(word):
    return any(x[1] == 1 for x in word)


def split(runs, many):
    out = [[]]
    for x in runs:
        if x[0] == 11 and x[1] == 0 and x[2] >= many:
            out.append([])
        else:
            out[-1].append(x)
    return [tuple(w) for w in out]


class Crossing:
    def __init__(self, directory):
        for name in ('crossing', 'returns'):
            subprocess.run(['g++', '-O2', '-o', os.path.join(directory, name), os.path.join(HERE, '..', 'c', name + '.cpp')],
                           check=True)
        self.returns = os.path.join(directory, 'returns')
        self.p = subprocess.Popen([os.path.join(directory, 'crossing')], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  text=True, bufsize=1)
        self.seen = {}

    def tape(self, question):
        b, arrival = question
        out = subprocess.run([self.returns, str(b), '1e13', str(arrival)], capture_output=True, text=True).stdout
        return tuple(tuple(map(int, x.split())) for x in out.splitlines())

    def runs(self, atoms, gaps, n=90):
        """the runs behind the left end after the crossings, or the reason why there is no answer; the gaps are the
        runs of t_5 between the atoms"""
        state, first, front = LEFT['L1']
        tape = parse(front) + ((11, 0, n),)
        last = 500 + sum(map(cells, atoms)) // 4
        for word, gap in zip(atoms, list(gaps) + [last]):
            tape += tuple(word) + ((11, 0, gap),)
        tape += parse(RIGHT['R1'], end=True)
        self.p.stdin.write(f'{state} {first} {LONG} ' + ' '.join('%d:%d:%d' % x for x in tape) + '\n')
        answer = self.p.stdout.readline().strip()
        return [tuple(map(int, x.split(':'))) for x in answer.split('|')[3].split()] if '|' in answer else answer

    def __call__(self, atoms, gaps, n=90):
        """what follows the left end, as a tuple of words and wall groups, or the reason why there is no answer"""
        key = tuple(atoms), tuple(gaps), n
        if key not in self.seen:
            out = self.runs(atoms, gaps, n)
            self.seen[key] = out if isinstance(out, str) else tuple(w for w in split(out, LONG) if w)
        return self.seen[key]


def names(answer):
    if isinstance(answer, str):
        return answer
    known = {w: n for n, w in WALLS.items()}
    return '  then  '.join(known.get(w, show(w)) for w in answer)


def census(cross):
    words, groups, parts, gaps = Counter(), Counter(), Counter(), Counter()
    with ThreadPoolExecutor() as pool:
        for tape in pool.map(cross.tape, [(b, a) for a in reversed(ARRIVALS) for b in (41, 66)]):
            atoms = split(tape, CUT)
            for w in atoms[1:-1]:
                if w and is_wall(w):
                    groups[w] += 1
                    parts.update(p for p in split(w, 2) if is_wall(p))
                elif w:
                    words[w] += 1
            runs = [x[2] for x in tape if x[0] == 11 and x[1] == 0 and x[2] >= CUT]
            for i, n in enumerate(runs[:-1]):
                left, right = atoms[i], atoms[i + 1]
                if i and left[-3:] == WALLS['P2'][-3:] and right[:3] == WALLS['P2'][:3]:
                    gaps['odd' if n % 2 else 'even'] += 1
    return words, groups, parts, gaps


def main():
    with tempfile.TemporaryDirectory() as directory:
        cross = Crossing(directory)
        words, groups, parts, gaps = census(cross)
        print(f'1. On {2 * len(ARRIVALS)} tapes: {sum(words.values())} words, {len(words)} different; '
              f'{sum(groups.values())} wall groups, {len(groups)} different')
        print(f'   cut at runs of 2 or more b the groups have {sum(parts.values())} parts, {len(parts)} different; the commonest:')
        for p, n in parts.most_common(8):
            print(f'   {n:6}  {names((p,))}')
        print(f'   run of b between two groups of double walls: {dict(gaps)}')

        print('2. One group through one word, the run between them even or odd')
        test = [w for w in words if len(w) <= 40]
        settled = set(test)
        for name, g in WALLS.items():
            count, examples, depends = Counter(), [], 0
            for w in test + FRESH:
                for odd in (0, 1):
                    r = cross([g, w], [60 + odd])
                    depends += r != cross([g, w], [62 + odd], 91)
                    if r == (w, g):
                        count['nothing changes'] += 1
                        continue
                    settled.discard(w)
                    if isinstance(r, str):
                        count[r] += 1
                    elif len(r) == 2 and r[1] == g:
                        count['only the word changes'] += 1
                    else:
                        count['the wall changes'] += 1
                        examples.append(f"{show(w)} ({'odd' if odd else 'even'}): {names(r)}")
            print(f'   {name}: {dict(count)}; not fixed by the parity: {depends}')
            for e in examples[:3]:
                print('        ' + e[:150])
        share = sum(words[w] for w in settled) / sum(words[w] for w in test)
        print(f'   settled words (no wall of the list changes them): {len(settled)} of {len(test)}, {share:.0%} of all occurrences')

        print('3. Two groups through one word, against the table used twice')
        count = Counter()
        common = [w for w, _ in words.most_common(60) if len(w) <= 40]
        for w in FRESH + common:
            for first in WALLS.values():
                for second in (WALLS['P2'], D):
                    for far in (0, 1):
                        for near in (0, 1):
                            one = cross([first, w], [60 + near])
                            if isinstance(one, str) or len(one) != 2:
                                count['first crossing not simple'] += 1
                                continue
                            got = cross([second, first, w], [60 + far, 60 + near])
                            if isinstance(got, str):
                                count['no answer: ' + got] += 1
                                continue
                            table = [cross([second, one[0]], [60 + odd]) for odd in (0, 1)]
                            fit = [not isinstance(t, str) and got == t + (one[1],) for t in table]
                            if not any(fit):
                                count['differs'] += 1
                            elif all(fit):
                                count['agrees'] += 1
                            else:
                                same = fit[far]
                                count['agrees, parity that of the run between the groups' if same else 'agrees, other parity'] += 1
        for k, n in count.most_common():
            print(f'   {n:6}  {k}')

        print('4. From one round to the next with settled words: new word, then P2 at even distance until nothing changes')
        new_word = Map()
        known = {parse('a b a b a')}
        now = list(known)
        for generation in range(1, 7):
            later, stopped = [], Counter()
            for w in now:
                answer = new_word(w, n=300, m=600)
                for part in split(answer[0], CUT) if answer else ():
                    path = [part]
                    while part:
                        r = cross([WALLS['P2'], part], [60])
                        if isinstance(r, str) or len(r) != 2 or r[1] != WALLS['P2']:
                            stopped['wall changed or no rest'] += 1
                            break
                        if r[0] in path:
                            for piece in split(r[0], CUT):
                                if piece and piece not in known:
                                    known.add(piece)
                                    later.append(piece)
                            break
                        part = r[0]
                        path.append(part)
            print(f'   round {generation}: {len(later)} new, runs of pieces in each {[len(w) for w in later]} {dict(stopped) or ""}')
            for w in later[:2]:
                print('        ' + show(w)[:130])
            now = later


if __name__ == '__main__':
    main()
