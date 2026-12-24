"""Writes the lists `words`, `startWords` and `cert` of lean/MSweep.lean (mirrored table of
1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---), or checks that the file has them.

The head sweeps left over cells it has not read.  A state of the search: the machine's state, the last W known cells
right of the head, from which states of the layout automaton the rest of the right side is accepted, and the end of
the word read so far (as far as it can begin a word of WORDS; '^' marks that nothing before it is left out).  The
search stops a branch at an event or at a word of WORDS; it fails if the head halts or runs into the unknown part of
the right side.  Then each state is cut down to the cells that are ever used from it on, which leaves 275 nodes.

WORDS was found by taking the 169 shortest words of up to 12 cells that never occur in the left tape at an event of
the first 3*10^6 steps, and dropping words as long as the search still succeeds.

usage: python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/msweep_gen.py [write]
"""
import os
import re
import sys

WORDS = ('110110010111', '00100010111', '00100100111', '10100010111', '^0010011100', '0001000100', '1011001000',
         '1100100111', '001110101', '101110101', '^0011100', '1100111', '000001', '111000', '111011', '1111')
W = 16
M = {'A0': (1, 1, 'B'), 'A1': (0, -1, 'E'), 'B0': (1, -1, 'C'), 'B1': (0, 1, 'E'), 'C0': (0, 1, 'A'),
     'C1': (0, -1, 'D'), 'D0': (1, -1, 'A'), 'D1': (1, 1, 'B'), 'E0': (0, -1, 'C'), 'E1': (0, 1, 'F'),
     'F0': (0, -1, 'C')}
# the layout automaton `ld`: 9 accepts, 10 rejects
LD = [(1, 2), (3, 10), (3, 5), (10, 4), (0, 10), (6, 10), (7, 9), (8, 10), (10, 5), (9, 9), (10, 10)]
# the starts of the theorems reach_left, next_q1 (w = 0, w > 0) and next_q2 (k = 0, k > 0):
# state, known cells left of the head (nearest first) and from the head on, accepting states of the rest, word read
STARTS = [('D', '', '00', {0}, '0'), ('A', '0', '1101101', set(), '0'), ('A', '0', '1101100', {5, 7}, '0'),
          ('D', '', '001001000101', set(), '^0'), ('D', '', '001001000100', {5, 7}, '^0')]


def lay(s, cells):
    for c in cells:
        s = LD[s][c]
    return s


def accepting(cells, rest):
    """The states from which these cells, then a tape accepted from `rest`, are accepted."""
    return frozenset(s for s in range(9) if lay(s, cells) == 9 or lay(s, cells) in rest)


def sweep(q, ls, rs, rest):
    """('event',) or ('left', state, cells, deepest cell used)."""
    t, p, deep = ls[::-1] + rs, len(ls), 0
    while True:
        if q == 'A' and p > 0 and not t[p] and not t[p - 1] and (lay(0, t[p + 1:]) == 9 or lay(0, t[p + 1:]) in rest):
            return 'event', deep
        if q == 'F' and t[p]:
            raise SystemExit('halts')
        t[p], d, q = M[q + str(t[p])]
        p += d
        if p < 0:
            return 'left', q, t, deep
        if p >= len(t):
            raise SystemExit('reads the unknown right side')
        deep = max(deep, p)


def read(word, c):
    """The end of the word that matters after reading c, or None if a word of WORDS is complete."""
    word += str(c)
    if any(word.endswith(w) for w in WORDS):
        return None
    prefixes = {w[:i] for w in WORDS for i in range(len(w))}
    return next(word[i:] for i in range(len(word) + 1) if word[i:] in prefixes | {''})


def cut(q, cells, rest, word, k):
    return q, tuple(cells[:k]), accepting(cells[k:], rest) if len(cells) > k else frozenset(rest), word


def certificate():
    first = []
    for q, ls, rs, rest, word in STARTS:
        r = sweep(q, [int(c) for c in ls], [int(c) for c in rs], rest)
        first.append(cut(r[1], r[2], rest, read(word[:-1], word[-1]), W))
    states, todo, child, used = set(first), list(first), {}, {}
    for s in todo:
        child[s], used[s] = [], 0
        for c in (0, 1):
            word = read(s[3], c)
            if word is None:
                continue
            r = sweep(s[0], [], [c] + list(s[1]), s[2])
            used[s] = max(used[s], r[-1])
            if r[0] == 'left':
                n = cut(r[1], r[2], s[2], word, W)
                child[s].append(n)
                if n not in states:
                    states.add(n)
                    todo.append(n)
    change = True
    while change:                    # the cells used from a state on, also by the states after it
        change = False
        for s in reversed(todo):
            u = max([used[s]] + [min(used[n] - 1, len(s[1])) for n in child[s]])
            change, used[s] = change or u > used[s], u
    small = {s: cut(s[0], list(s[1]), s[2], s[3], used[s]) for s in todo}
    pool = sorted(set(small.values()), key=lambda n: (len(n[1]), len(n[2]), n[0], n[1], sorted(n[2]), n[3]))
    nodes, index, after = [], {}, []

    def add(n):
        if n not in index:
            index[n] = len(nodes)
            nodes.append(n)
        return index[n]
    starts = [add(small[s]) for s in first]
    for q, cells, rest, word in nodes:
        out = []
        for c in (0, 1):
            w2 = read(word, c)
            r = ('event',) if w2 is None else sweep(q, [], [c] + list(cells), rest)
            if r[0] == 'event':
                out.append(None)
                continue
            fit = [n for n in pool if n[0] == r[1] and n[3] == w2 and tuple(r[2][:len(n[1])]) == n[1] and
                   n[2] <= accepting(r[2][len(n[1]):], rest)]
            out.append(add(min(fit, key=lambda n: n not in index)))
        after.append(out)
    rank = {}

    def zeros(i, path=()):
        assert i not in path, 'the zeros beyond the left end go round in a circle'
        if i not in rank:
            rank[i] = 0 if after[i][0] is None else 1 + zeros(after[i][0], path + (i,))
        return rank[i]
    return starts, nodes, after, [zeros(i) for i in range(len(nodes))], len(todo)


def lean():
    starts, nodes, after, rank, searched = certificate()
    print('states searched', searched, ' nodes', len(nodes), ' nodes of the starts', starts, ' largest rank', max(rank))

    def cells(w):
        return '[' + ', '.join('true' if int(c) else 'false' for c in w) + ']'

    def words(name, ws):
        return 'def %s : List (List Bool) := [\n  %s]\n' % (name, ',\n  '.join(map(cells, ws)))
    rows = ['⟨.%s, %s, %d, %s, %s, %d, %d, %d⟩' % (
        q, cells(w), sum(1 << s for s in rest), 'true' if word[:1] == '^' else 'false', cells(word.strip('^')),
        rank[i], after[i][0] or 0, after[i][1] or 0) for i, (q, w, rest, word) in enumerate(nodes)]
    return {'words': words('words', [w for w in WORDS if w[0] != '^']),
            'startWords': words('startWords', [w[1:] for w in WORDS if w[0] == '^']),
            'cert': 'def cert : List Nd := [\n  %s]\n' % ',\n  '.join(rows), 'node0': 'def node0 : Nd := %s\n' % rows[0]}


def main():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'MSweep.lean')
    text = new = open(path).read()
    for name, block in lean().items():
        new = re.sub(r'def %s : .*?\n(?=\n)' % name, lambda m: block, new, count=1, flags=re.S)
    if sys.argv[1:] == ['write']:
        open(path, 'w').write(new)
    print('lean/MSweep.lean', 'written' if sys.argv[1:] == ['write'] else 'is up to date' if new == text else 'DIFFERS')


if __name__ == '__main__':
    main()
