"""group_meetings.py : which groups of walls meet, in the runs from blank tape (groups.py).

    python3 group_meetings.py           about 15 seconds
    python3 group_meetings.py 40000     about 80 seconds
    python3 group_meetings.py 40000 table    also print the rows for lean/GroupMeetings.lean

Two groups meet when a visit of the head to the group behind needs the walls of the group in front.  The end of the tape is not a group here.
1. For each stretch of the run: the number of meetings, the kinds (walls behind, tokens between, walls in front) and how many of them are new,
   the most visits of the head between the sending of the two groups, and the most tokens between them when they meet.
2. How often each distance comes up.
3. The commonest kinds, and what one visit makes of them.
"""
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from groups import STARTS, Tape, shown
from right_end import trip
from trip_rules import token

EDGES = [0] + [1000 * 2 ** k for k in range(8)]
OFTEN = 3                           # a kind is in the table if it comes up so many times in the two runs


def run(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    tape, found = Tape(row[:-1]), []
    for k in range(n):
        j, _ = tape.step(j)
        found += [(k,) + x for x in tape.meetings]
        tape.meetings.clear()
    return name, found


def show(row):
    return ' '.join(str(x) if token(x) else x[0] + (x[1] if x[0] == '?' else '' if x[0] in 'UH' else str(x[1])) for x in row)


def one_visit(kind, front):
    """the row with as few of the tokens in front as it takes, the row after a visit, and whether the visit came through; None if it takes more"""
    behind, between, walls = kind
    for many in range(len(front) + 1):
        row = behind + between + walls + front[:many]
        got = shown(trip, row)
        if got:
            return row, tuple(got[0]), got[1]
    return None


def lean(row):
    return '[' + ', '.join(f'tok {x}' if token(x) else x[0] if x[0] in 'UH' else f'{x[0]} {x[1]}' for x in row) + ']'


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    with ProcessPoolExecutor() as pool:
        runs = list(pool.map(run, [(name, n) for name in STARTS]))
    kinds, fronts = Counter(), {}
    for name, found in runs:
        print(f'{name}: {n} tokens taken, {len(found)} meetings')
        seen = set()
        for a, b in zip(EDGES, EDGES[1:]):
            part = [x for x in found if a <= x[0] < b]
            if not part:
                continue
            here = {x[2:5] for x in part}
            print(f'  tokens {a} to {min(b, n)}: {len(part)} meetings, {len(here)} kinds, {len(here - seen)} new; '
                  f'at most {max(x[1] for x in part)} visits apart, at most {max(len(x[3]) for x in part)} tokens between')
            seen |= here
        print('  visits apart:', ', '.join(f'{d}: {c}' for d, c in sorted(Counter(x[1] for x in found).items())))
        kinds.update(x[2:5] for x in found)
        for x in found:
            fronts.setdefault(x[2:5], Counter())[x[5][:12]] += 1
    print(f'{len(kinds)} kinds in {sum(kinds.values())} meetings; {sum(c == 1 for c in kinds.values())} came up once')
    for kind, times in kinds.most_common():
        if times < OFTEN:
            break
        got = one_visit(kind, fronts[kind].most_common(1)[0][0])
        words = f'{times:3}  {show(kind[0])} | {show(kind[1])} | {show(kind[2])}'
        print(words, '->', f'{show(got[0])} : {show(got[1])} ({got[2]})' if got else 'goes on')
        if got and len(sys.argv) > 2 and not any(x[0] == '?' for x in got[0] + got[1] if not token(x)):
            print(f'  ({lean(got[0])}, {lean(got[1])}, {got[2]}),')


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
