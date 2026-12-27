"""charge_rule.py : how wall groups move the pieces of a tape: a cellular automaton with charges (measured).

    python3 charge_rule.py            about 1 minute

A piece of 11 + 6 q cells has the charge q: a = -1, b = 0, c = 1, d = 2, <29> = 3, <35> = 4, ...  The pieces of a tape are
its slots.  A wall group sees them as even, odd, even, ...  When it passes

    a charge -1 in an odd slot hops one slot to the right, and in an even slot it stays;
    if the group is D, every positive charge then moves one slot to the left;
    charges that meet in one slot are added, but a slot holds at least -1: of two charges -1 one goes on to the right.

rule() is this, and the rest of the file compares it with the machine.
"""
import random
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from round_rule import parse
from wall_table import D, Crossing, census, double
from word_recursion import Machine, behind

PAD = 40        # empty slots around a word


def rule(charges, is_d, odd):
    """the slots {number: charge} after one group; also whether two charges -1 met with a third close behind"""
    slots, carry, crowd = {}, 0, False
    line = list(charges) + [0] * 8
    for i, q in enumerate(line):
        if (i + odd) % 2 and q == -1 and not carry:
            carry = -1
            continue
        q += carry
        carry = min(q + 1, 0)
        crowd |= carry < 0 and (line[i + 1] < 0 or line[i + 1] == 0 and line[i + 2] < 0)
        slots[i] = max(q, -1)
    if is_d:
        moved = Counter()
        for i, q in slots.items():
            moved[i - (q > 0)] += q
        slots = moved
    return {i: q for i, q in slots.items() if q}, crowd


def charges(runs):
    """one charge for each piece; None if there is a wall or a piece of another length"""
    if any(cut or (length - 11) % 6 for length, cut, _ in runs):
        return None
    return [(length - 11) // 6 for length, _, n in runs for _ in range(n)]


def word(line):
    out = []
    for q in line:
        if out and out[-1][0] == 11 + 6 * q:
            out[-1] = (out[-1][0], 0, out[-1][2] + 1)
        else:
            out.append((11 + 6 * q, 0, 1))
    return tuple(out)


def machine_slots(cross, line, wall, odd):
    """what the machine makes of a word; the slots are counted from a lone a in front of it, which hops if odd"""
    runs = cross.runs([wall, word([-1] + [0] * (PAD - 1) + line + [0] * (PAD - 1) + [-1])], [60 + odd])
    if isinstance(runs, str):
        return None
    end = next((i for i, x in enumerate(runs) if x[1] == 1), len(runs))
    out = charges(runs[:end])
    if out is None or not any(out):
        return None
    mark = next(i for i, q in enumerate(out) if q)
    found = {i - mark + odd - PAD: q for i, q in enumerate(out) if q}
    return {i: q for i, q in found.items() if -PAD // 2 < i < len(line) + PAD // 2}


def compare(cross, lines):
    good = Counter()
    for line, weight in lines:
        for wall in (double(2), double(3), D):
            for odd in (0, 1):
                want, crowd = rule(line, wall == D, odd)
                good['crowd' if crowd else 'free', machine_slots(cross, line, wall, odd) == want] += weight
    return good


def report(name, good):
    for kind, text in (('free', 'no three charges -1 close together'), ('crowd', 'three charges -1 close together')):
        print(f'   {name}, {text}: {good[kind, True]} of {good[kind, True] + good[kind, False]}')


def next_tape(machine, pool):
    """tapes of n and n + 1 words, each word a, a b a or a b a b a: does the rule for the wall group of the last word give
    the second image from the first, up to the image of the word `back` places before the end?"""
    texts = {'a': 'a', 'A': 'a b a', 'U': 'a b a b a'}
    random.seed(5)
    lists = [([random.choice(kinds) for _ in range(22)], [random.randint(80, 90) for _ in range(22)])
             for kinds in ('AU', 'AAU', 'AUa', 'AUUUU') * 3]

    def image(job):
        (kinds, gaps), n = job
        out = []
        for length, cut, many in behind(machine.round([parse(texts[k]) for k in kinds[:n]], gaps[:n], 60)[0]):
            if cut or (length - 11) % 6:
                break
            out += [(length - 11) // 6] * many
        return out

    jobs = [(i, n) for i in range(len(lists)) for n in range(12, 23)]
    images = dict(zip(jobs, pool.map(lambda j: image((lists[j[0]], j[1])), jobs)))
    for back in (4, 6, 8, 10):
        good = Counter()
        for i, n in jobs:
            if n < 22:
                kinds, gaps = lists[i]
                size = 5 * sum(gaps[:n - back])
                old, new = images[i, n][:size], images[i, n + 1][:size]
                want = [rule(old, kinds[n] == 'A', odd)[0] for odd in (0, 1)]
                good[kinds[n] == 'A', any(same(w, {k: q for k, q in enumerate(new) if q}) for w in want)] += 1
        print(f'   {back:2} words before the end: a b a added {good[True, True]} of {good[True, True] + good[True, False]}, '
              f'a or a b a b a added {good[False, True]} of {good[False, True] + good[False, False]}')


def same(one, two):
    """equal up to a common shift, without the last charges, which may fall outside one of the two pictures"""
    one, two = ([(i - min(x), x[i]) for i in sorted(x)] for x in (one, two))
    many = min(len(one), len(two)) - 3
    return many > 5 and one[:many] == two[:many]


def main():
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(4) as pool:
        machine = Machine(directory)
        crosses = [Crossing(directory) for _ in range(4)]

        def spread(lines):
            return sum(pool.map(compare, crosses, (lines[i::4] for i in range(4))), Counter())

        random.seed(1)
        lines = [[random.choice((-1, -1, 0, 0, 0, 1, 2, 3)) for _ in range(random.randint(1, 9))] for _ in range(1500)]
        print('1. One wall group (P_2, P_3 or D, even or odd) through one word: is it the word of the rule?')
        report('random words', spread([(line, 1) for line in lines if any(line)]))
        words, _, _, _ = census(crosses[0])
        lines = [(charges(w), 1) for w in words if len(w) <= 40]
        print(f'   words of the tapes of b = 41 and 66: {len(lines)}, of them with other pieces: {sum(q is None for q, _ in lines)}')
        report('words of the tapes', spread([x for x in lines if x[0]]))
        print('2. A word is added at the end: is the image of the words before it changed by the rule?')
        next_tape(machine, pool)


if __name__ == '__main__':
    main()
