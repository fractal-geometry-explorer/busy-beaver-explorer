"""one_wall.py : one single wall, and what the right end writes, in terms of charges (measured).

    python3 one_wall.py            about 1 minute

A piece of 11 + 6 q cells has the charge q (charge_rule.py).  A wall is the cut in <4>' <2>; with the a behind it, it takes
one place.  It runs to the right and changes the places in pairs (first, second):

    first >= 0 :  (first, second) -> (first - 1, second + 1);      first = -1 :  nothing changes.

Two walls one after the other are a group P_j.  The rule fails only if a wall meets three charges -1, the first of them
as the first of a pair ("bad meeting").  A wall that reaches the right end writes a a a there; between two walls the end
adds one b a visit.  If the cells between a wall and the next one are d, the a a a of the next one stands
floor(d / 11) + 2 places behind the a a a of the first; the first a is always the first of a pair.
"""
import random
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product

from charge_rule import charges, word
from round_rule import LEFT, RIGHT, cells, parse
from word_recursion import Machine, unit

WALL = parse("<4>' <2> a")
BEFORE = 11             # places between the wall and the word
HALTS = (-1, -1, -1, 2, 2, 2, 0, -1, -1, -1, 2, 1, -1, -1, -1, 2, 0, -1)
TABLE = '1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA'


def pairs(line, start):
    """the pair rule from place `start` on, in place; the place of a bad meeting, or None"""
    for i in range(start, len(line) - 1, 2):
        if line[i] >= 0:
            line[i] -= 1
            line[i + 1] += 1
        elif line[i:i + 3] == [-1] * 3:
            return i
    return None


def tape_with(line, before=BEFORE, n=60):
    return parse(LEFT['L1'][2]) + ((11, 0, n),) + WALL + ((11, 0, before),) + (word(line) if line else ()) + \
        ((11, 0, 300),) + parse(RIGHT['R1'], end=True)


def behind_wall(machine, line, before=BEFORE):
    """the charges from the first place of the word on, after the wall has passed"""
    stop = 10 + (cells(word(line) if line else ()) + 11 * (before + 45)) // 16         # 16 cells a visit
    stop += (1 - stop) % 3                                  # the left end is in its state L1 at these visits
    tape = machine.follow(tape_with(line, before), [stop])[0]
    end = next((i for i, x in enumerate(tape) if i > 1 and (x[1] or (x[0] - 11) % 6)), len(tape))
    out = charges(tape[2:end])
    first = next(i for i, q in enumerate(out) if q)         # the wall leaves -1 1 -1 1 ... behind
    return out[first + before + 1:]


def one_word(machine, pool):
    print('1. One wall through one random word (charges -1 to 5)')
    random.seed(1)
    choice = (-1, -1, -1, 0, 0, 0, 1, 2, 3, 4, 5)
    jobs = [([random.choice(choice) for _ in range(random.randint(1, 14))], before)
            for _ in range(1500) for before in (11, 12)]
    good = Counter()

    def test(job):
        line, before = job
        want = [0] * (before + 1) + line + [0] * 20
        bad = pairs(want, 0) is not None
        return bad, behind_wall(machine, line, before)[:len(line) + 10] == want[before + 1:][:len(line) + 10]

    for x in pool.map(test, jobs):
        good[x] += 1
    print(f'   the pair rule is right in {good[False, True]} of {good[False, True] + good[False, False]} cases '
          f'without a bad meeting, and in {good[True, True]} of {good[True, True] + good[True, False]} with one')


class Automaton:
    """a wall as a finite automaton: two words lead to the same state if the wall does the same to whatever follows"""

    def __init__(self, machine, pool, letters=(-1, 0, 1), look=14):
        self.next, self.known = {}, {}
        tails = [tail for n in range(4) for tail in product(letters, repeat=n)]
        name, queue = {}, [()]
        while queue:
            todo, queue = queue, []
            for u in todo:
                rows = list(pool.map(lambda v: self.out(machine, u + v), tails))
                done = 0
                while len({row[done] for row in rows}) == 1:
                    done += 1
                self.next[u] = name.setdefault(tuple(tuple(row[done:done + look]) for row in rows), u), rows[0][:done]
                if self.next[u][0] == u:
                    queue += [u + (x,) for x in letters]
        self.states = len(name)

    def out(self, machine, line):
        if line not in self.known:
            self.known[line] = behind_wall(machine, list(line))
        return self.known[line]

    def __call__(self, line):
        state, out = (), []
        for x in line:
            new, written = self.next[state + (x,)]
            out += written[len(self.next[state][1]):]
            state = new
        return out


def automaton(machine, pool):
    print('2. Words of charges -1, 0, 1: a wall as a finite automaton, bad meetings included')
    wall = Automaton(machine, pool)
    lines = [[random.choice((-1, -1, 0, 1)) for _ in range(random.randint(15, 40))] + [0] * 12 for _ in range(1500)]
    good = sum(pool.map(lambda line: behind_wall(machine, line)[:len(wall(line))] == wall(line), lines))
    print(f'   {wall.states} states; right for {good} of {len(lines)} random words of 27 to 52 places')


def walls(tape):
    """the cells between the walls of a tape, from right to left"""
    places, x = [], 0
    for length, cut, n in tape:
        if cut == 1 and length == 4:
            places.append(x)
        x += length * n
    return [b - a for a, b in zip(places, places[1:])][::-1]


def image(distances):
    """the charges written by walls at these distances, from the pair rule and the rule for the right end; None after a
    bad meeting"""
    line = [0] * 41 + [-1] * 3
    pairs(line, 1)
    end = 41
    for d in distances:
        end += d // 11 + 2
        line = (line + [0] * end)[:end]
        line[:4] = [0] * 4                      # the left border of the picture is not part of the image
        if pairs(line, end % 2) is not None:
            return None
        line += [-1] * 3
    line[:4] = [0] * 4
    return strip(line)


def strip(line):
    some = [i for i, q in enumerate(line) if q]
    return line[some[0]:some[-1] + 1]


def images(machine, pool):
    print('3. The image of a random list of 2 to 7 words from the walls that the left end sends, 90 to 130 b apart')
    names = {'a': parse('a'), 'u': parse('a b a b a'), 'c': parse('c b c b c'),
             '1': unit(1), '2': unit(2), 'A': parse('a b a')}

    def test(job):
        kinds, gaps = job
        words = [names[k] for k in kinds]
        far = 5 * sum(gaps) // 2 + 400
        tape = parse(LEFT['L1'][2]) + ((11, 0, 60),)
        for w, gap in zip(words, gaps[:-1] + [far]):
            tape += w + ((11, 0, gap),)
        tape += parse(RIGHT['R1'], end=True)
        now = cells(tape) * 3 / 22
        sent = 2 * now - 3 * far + 20           # all words are eaten and no wall has reached the right end
        seen = machine.follow(tape, [int(sent)] + [int(sent + now * k / 4) for k in range(1, 17)])
        want = image(walls(seen[0]))
        if want is None:
            return 'a bad meeting'
        last = next(t for t in seen if len(walls(t)) == 0 and not any(x[1] == 1 and x[0] == 4 for x in t))
        start = next(i for i, x in enumerate(last) if x[0] == 11)
        return strip(charges(last[start:-1])) == want

    for text, kinds in (('a, ababa, cbcbc', 'auc'), ('a, ababa, cbcbc, T_1, T_2', 'auc12'), ('ababa and aba', 'uuA')):
        jobs = []
        for _ in range(60):
            n = random.randint(2, 7)
            jobs.append(([random.choice(kinds) for _ in range(n)], [random.randint(90, 130) for _ in range(n)]))
        results = list(pool.map(test, jobs))
        good = Counter(results)
        print(f'   {text}: right to the last piece {good[True]}, wrong {good[False]}, a bad meeting {good["a bad meeting"]}')
        if 'A' in kinds:
            both = sum((r == 'a bad meeting') == ('A' in job[0]) for r, job in zip(results, jobs))
            print(f'      a bad meeting exactly if there is an aba: {both} of {len(jobs)}')


def halting():
    print('4. A wall and a word that make the machine halt, run step by step')
    tape, value = {}, 1
    x = 0
    for length, _, n in tape_with(list(HALTS)):
        for _ in range(n):
            for _ in range(length):
                tape[x] = value
                x, value = x + 1, 1 - value
            value = 1 - value                   # equal cells meet at a cut
    rules = TABLE.split('_')
    state, x, steps = 0, 1, 0
    while steps < 10 ** 7:
        rule = rules[state][3 * tape.get(x, 0):][:3]
        if rule == '---':
            print(f'   {HALTS}: halts after {steps} steps')
            return
        tape[x], x, state = int(rule[0]), x + (1 if rule[1] == 'R' else -1), 'ABCDEF'.index(rule[2])
        steps += 1
    print('   no halt in 10^7 steps')


def main():
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(4) as pool:
        machine = Machine(directory)
        one_word(machine, pool)
        automaton(machine, pool)
        images(machine, pool)
        halting()


if __name__ == '__main__':
    main()
