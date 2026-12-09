"""The re-typing table: for every short word (1 to 4 cells) and every protocol of the tape behind it, which protocol
the word answers as seen from the right, and whether it is a digit (0 -> 1 without a call, 1 -> 0 with one call
passed on) or a x3 multiplier (three calls passed on, word unchanged).  Protocols, as (call -> answer) behaviour of an
abstract tape: Q0 (D->B, C->E), Q0d (D->B, C->D), Q1 (A->B), Q2 (A->C, D->C).
usage: python3 table.py"""
import itertools
from resp import run

PROTO = {'Q0': {'D': 'B', 'C': 'E'}, 'Q0d': {'D': 'B', 'C': 'D'}, 'Q1': {'A': 'B'}, 'Q2': {'A': 'C', 'D': 'C'}}
# an incoming "add one" in each protocol, as the sequence of entry states and the answers wanted
INCOMING = {'Q0': [('D', 'B'), ('C', 'E')], 'Q0d': [('D', 'B'), ('C', 'D')], 'Q1': [('A', 'B')], 'Q2': [('A', 'C'), ('D', 'C')]}


def call(word, s, left):
    """one call into word (cells nearest first) in state s; the tape behind answers per protocol `left`.
    Returns (exit state, new word, calls made) or None."""
    # run with answers computed on the fly: resp.run needs the list; calls' states decide the answers
    answers = []
    for _ in range(8):
        r = run(word, s, answers, len(answers) + 1)
        if r[0] == 'HALT':
            return None
        if r[0] != '?':
            return r[0], list(reversed(r[2])), r[1]   # resp.run gives the cells far end first
        cs = r[1][-1]
        if cs not in PROTO[left]:
            return None
        answers.append(PROTO[left][cs])
    return None


UNIT = {'Q0': 'C', 'Q0d': 'C', 'Q1': 'A', 'Q2': 'AD'}


def units(calls, left):
    return sum(1 for c in calls if c.split('>')[0] in UNIT[left])


def seq(word, steps, left):
    """a sequence of calls (entry, wanted answer) into word; -> (final word, units passed on) or None"""
    total = 0
    for s, want in steps:
        r = call(word, s, left)
        if r is None or r[0] != want:
            return None
        word = r[1]
        total += units(r[2], left)
    return word, total


def behaves(word, left, out):
    if out == 'Q1':
        a = seq(word, [('A', 'B')], left)
        if a is None:
            a = seq(word, [('A', 'D'), ('D', 'B'), ('C', 'D'), ('A', 'B')], left)
        return a
    if out == 'Q2':
        a = seq(word, [('A', 'C')], left); d = seq(word, [('D', 'C')], left)
        return a if a and d and a == d else None
    a = seq(word, INCOMING[out], left)
    if a is None and out in ('Q0', 'Q0d'):
        a = seq(word, [('D', 'B'), ('C', 'B'), ('C', 'E' if out == 'Q0' else 'D')], left)
    return a


def _old_behaves(word, left, out):
    """does word, in front of a `left` tape, answer one `out` call?  -> (new word, calls) or None.
    Q0/Q0d incoming: D-call must change nothing, then the C-call; Q2: A and D must agree."""
    res = []
    for s, want in INCOMING[out]:
        r = call(word, s, left)
        if r is None or r[0] != want:
            return None
        res.append(r)
    if out in ('Q0', 'Q0d'):
        if res[0][1] != word or res[0][2]:
            return None
        return res[1][1], len(res[1][2])
    if out == 'Q2':
        if res[0][1] != res[1][1] or len(res[0][2]) != len(res[1][2]):
            return None
        return res[0][1], len(res[0][2])
    return res[0][1], len(res[0][2])


def table():
  rows = []
  for n in range(1, 5):
    for bits in itertools.product([0, 1], repeat=n):
        w = list(bits)   # nearest first
        for left in PROTO:
            for out in PROTO:
                b = behaves(w, left, out)
                if b is None:
                    continue
                w2, ncalls = b
                w2 = list(w2)
                if ncalls == 0:
                    b2 = behaves(w2, left, out)
                    if b2 and b2[0] == w and b2[1] == 1:
                        rows.append((out, left, 'digit', ''.join(map(str, reversed(w))), ''.join(map(str, reversed(w2)))))
                elif ncalls == 3 and w2 == w:
                    rows.append((out, left, 'x3', ''.join(map(str, reversed(w))), ''))
  return sorted(set(rows))


if __name__ == '__main__':
    for r in table():
        print('%-4s over %-4s %-5s %s %s' % r)
