"""group_gaps.py : why groups of walls that meet were sent close together (runs from blank tape, groups.py).

    python3 group_gaps.py           about 20 seconds
    python3 group_gaps.py 40000     about 90 seconds

At a visit without a bad meeting a group takes two tokens in front, leaves two behind and lets the visit through, so the distances to the groups in front and
behind stay the same.  At any other visit it closes the distance in front by (tokens taken) - 2 (visits let through), and the distance behind by 2 - (tokens left).
1. Checked at every meeting: the tokens that the left end has left between the sending of the two groups (two for each visit of the head, less those it has taken)
   = tokens still between them + tokens closed by the group behind + tokens closed by the group in front + 2 (walls sent together in the one in front).
   What a third group between them has closed before it was gone is counted for the one in front.
2. How many tokens were closed in the meetings.
3. For each group, its stumbles: the visits that change a distance, with fewer than five others between them.
4. The longest stretch of empty tokens, looked at every 20 tokens taken: a wall can close the distance by one visit for every three of them (lean/GroupGaps.lean).
"""
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from groups import STARTS, Tape

QUIET = 5                           # visits without a change after which a stumble is over
LOOK = 20


class Watched(Tape):
    """notes the stumbles of each group"""

    def __init__(self, tokens):
        super().__init__(tokens)
        self.stumbles, self.groups_seen = Counter(), []

    def visit(self, i, times):
        g = self.groups[i]
        while times and i < len(self.groups) and self.groups[i] is g:
            super().visit(i, 1)
            times -= 1
            if not g.end:
                self.note(g)
        if times:
            self.groups[i - 1].owed += times

    def note(self, g):
        if not hasattr(g, 'quiet'):
            g.quiet, g.stumbles = QUIET, 0
            self.groups_seen.append(g)
        if g.closed != (0, 0):
            if g.quiet >= QUIET:
                g.cost = 0, 0
            g.cost = g.cost[0] + g.closed[0], g.cost[1] + g.closed[1]
            g.quiet = 0
        else:
            g.quiet += 1
            if g.quiet == QUIET and hasattr(g, 'cost'):
                self.stumbles[g.cost] += 1
                g.stumbles += 1


def run(job):
    name, n = job
    j, row, _, _ = STARTS[name]
    tape, zeros = Watched(row[:-1]), 0
    for k in range(n):
        j, _ = tape.step(j)
        if k % LOOK == 0:
            for g in tape.groups:
                stretch = 0
                for x in g.tokens:
                    stretch = 0 if x else stretch + 1
                    zeros = max(zeros, stretch)
    return name, tape.meetings, tape.stumbles, Counter(g.stumbles for g in tape.groups_seen), zeros


def line(counts):
    return ', '.join(f'{x}: {c}' for x, c in sorted(counts.items()))


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    ok = True
    with ProcessPoolExecutor() as pool:
        for name, meetings, stumbles, costly, zeros in pool.map(run, [(name, n) for name in STARTS]):
            right = sum(m[5] == len(m[2]) + m[6] + m[7] + 2 * m[8] for m in meetings)
            ok = ok and right == len(meetings)
            print(f'{name}: {n} tokens taken, {len(meetings)} meetings, the balance is right in {right}')
            print('  tokens closed by the group behind:', line(Counter(m[6] for m in meetings)))
            print('  tokens closed by the group in front:', line(Counter(m[7] for m in meetings)))
            print(f'  stumbles that end: {sum(stumbles.values())}; what they close in front and behind:',
                  ', '.join(f'{c}: {k}' for c, k in stumbles.most_common(8)))
            print('  groups by the number of stumbles:', line(costly))
            print('  most empty tokens in a row:', zeros)
    sys.exit(not ok)


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
