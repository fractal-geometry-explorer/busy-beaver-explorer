#!/usr/bin/env python3
"""The closed set of tapes behind lean/Letters.lean; writes lean/LettersSet.lean.

    python3 letters_set.py            search, print the sizes, write the Lean file
    python3 letters_set.py M K        only search, with other limits (see below)

Right of the head the tape is read from its far end by an automaton for "letters 100, 1010, 1110, then 101, 111 or 1, then blank".  Up to
M cells next to the head may fit no letter yet, and the last K cells are remembered.  For this fixed automaton the exact set of cells that
can stand left of the head, together with each state, is a regular language; it comes from a saturation as for pushdown systems (moving
right pushes a cell on the left side, moving left pops one).  A subset construction makes it the left automaton.  Lean checks the result.
"""
import collections
import os
import sys

TEXT = '1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA'
TRANS = {(q, b): None if e[0] == '-' else (e[0], e[1], e[2])
         for q, row in zip('ABCDEF', TEXT.split('_')) for b, e in (('0', row[:3]), ('1', row[3:]))}
LETTERS = ['100', '1010', '1110']
ENDS = ['101', '111', '1']
BLANK = frozenset([None])          # an item: None = blank so far; a string s = the cells after s would be a word


def read(items, x):
    """The items after one more cell x (nearer to the head)."""
    new = set()
    for i in items:
        if i is None:
            if x == '0':
                new.add(None)
            new.update(e[:-1] for e in ENDS if e[-1] == x)
        elif i == '':
            new.update(l[:-1] for l in LETTERS if l[-1] == x)
        elif i[-1] == x:
            new.add(i[:-1])
    return frozenset(new)


def push(r, x, M, K):
    """Right states are (items, cells that fit no letter, last cells), or 'dead'."""
    if r == 'dead':
        return r
    items, rest, last = r
    if not rest:
        new = read(items, x)
        if new:
            return (new, '', '' if new == BLANK else (x + last)[:K])
    return 'dead' if len(rest) >= M else (items, x + rest, (x + last)[:K])


def right_automaton(M, K):
    states = [(BLANK, '', '')]
    seen = set(states)
    for r in states:
        for x in '01':
            n = push(r, x, M, K)
            if n not in seen:
                seen.add(n)
                states.append(n)
    states = [r for r in states if r != 'dead'] + ['dead']
    index = {r: i for i, r in enumerate(states)}
    return states, [index[push(r, x, M, K)] for r in states for x in '01']


def left_language(rtab):
    """Saturation from "state E on a new left cell, any word right of it".  Nodes are (state, right state) and None, the blank tape;
    into[t] holds the edges (s, x): a left side of s followed by the cell x is a left side of t.  same[s]: every one of s is one of t."""
    before = collections.defaultdict(list)
    for i, t in enumerate(rtab):
        before[t].append((i // 2, 'x01'[1 + i % 2]))
    into, same, pops = collections.defaultdict(set), collections.defaultdict(set), collections.defaultdict(list)
    active, todo, wake = set(), [], []

    def edge(s, x, t):
        if (s, x) not in into[t]:
            into[t].add((s, x))
            todo.append((s, x, t))

    def include(s, t):
        if s != t and t not in same[s]:
            same[s].add(t)
            for e in list(into[s]):
                edge(*e, t)

    def pop(s, x, q, r):
        t = (q, rtab[2 * r + int(x)])
        include(s, t)
        wake.append(t)

    def activate(node):
        if node in active:
            return
        active.add(node)
        q, r = node
        for r1, c in before[r]:
            if TRANS[q, c] is None:
                continue
            w, d, q1 = TRANS[q, c]
            if d == 'R':
                edge(node, w, (q1, r1))
                wake.append((q1, r1))
            else:
                r2 = rtab[2 * r1 + int(w)]
                pops[node].append((q1, r2))
                for s, x in list(into[node]):
                    pop(s, x, q1, r2)

    edge(None, '0', None)
    return into, same, pops, active, todo, wake, edge, include, pop, activate


def search(M, K):
    states, rtab = right_automaton(M, K)
    into, same, pops, active, todo, wake, edge, include, pop, activate = left_language(rtab)
    for i, r in enumerate(states):
        if r != 'dead' and not r[1] and r[0] == frozenset(['']):
            n = ('E', rtab[2 * i])
            include(None, n)
            activate(n)
    while todo or wake:
        while wake:
            activate(wake.pop())
        if todo:
            s, x, t = todo.pop()
            for t1 in list(same[t]):
                edge(s, x, t1)
            for q, r in list(pops[t]):
                pop(s, x, q, r)
    # subset construction
    out = collections.defaultdict(set)
    for t in into:
        for s, x in into[t]:
            out[s, x].add(t)

    def close(nodes):
        nodes, stack = set(nodes), list(nodes)
        while stack:
            for t in same[stack.pop()]:
                if t not in nodes:
                    nodes.add(t)
                    stack.append(t)
        return frozenset(nodes)

    def follow(nodes, x):
        return close(t for s in nodes for t in out[s, x])
    start = close([None])
    while not follow(start, '0') <= start:
        start |= follow(start, '0')
    sets, index, ltab = [start], {start: 0}, []
    for s in sets:
        for x in '01':
            n = start if s == start and x == '0' else follow(s, x)
            if n not in index:
                index[n] = len(sets)
                sets.append(n)
            ltab.append(index[n])
    return states, rtab, ltab


def closed_set(ltab, rtab, steps=5):
    """All situations (state, cell under the head, left state, right state) that follow from the one after some steps from blank tape."""
    t, p, q, lo, hi = collections.defaultdict(lambda: '0'), 0, 'A', 0, 0
    for _ in range(steps):
        w, d, q = TRANS[q, t[p]]
        t[p] = w
        p += 1 if d == 'R' else -1
        lo, hi = min(lo, p), max(hi, p)
    l = r = 0
    for i in range(lo, p):
        l = ltab[2 * l + int(t[i])]
    for i in range(hi, p, -1):
        r = rtab[2 * r + int(t[i])]
    seen = {(q, t[p], l, r)}
    stack = list(seen)
    while stack:
        q, h, l, r = stack.pop()
        if TRANS[q, h] is None:
            continue
        w, d, q1 = TRANS[q, h]
        if d == 'R':
            l1 = ltab[2 * l + int(w)]
            new = [(q1, str(i % 2), l1, i // 2) for i, x in enumerate(rtab) if x == r]
        else:
            r1 = rtab[2 * r + int(w)]
            new = [(q1, str(i % 2), i // 2, r1) for i, x in enumerate(ltab) if x == l]
        for n in new:
            if n not in seen:
                seen.add(n)
                stack.append(n)
    return seen


def wrap(s, width=126):
    lines, cur = [], ''
    for w in s.split(' '):
        if cur and len(cur) + len(w) + 1 > width:
            lines.append(cur)
            cur = w
        else:
            cur = cur + ' ' + w if cur else w
    return '\n   '.join(lines + [cur])


def lean(states, rtab, ltab, conf):
    nl, nr = len(ltab) // 2, len(rtab) // 2
    bits = 0
    for q, h, l, r in conf:
        bits |= 1 << ((('ABCDEF'.index(q) * 2 + int(h)) * nl + l) * nr + r)

    def table(tab, n):
        return wrap('#[' + ', '.join('[' + ', '.join('(%d, %s)' % (i // 2, 'true' if i % 2 else 'false')
                                                   for i, x in enumerate(tab) if x == q) + ']' for q in range(n)) + ']')

    def items(r):
        if r == 'dead' or r[1]:
            return '[]'
        cells = {'0': 'false', '1': 'true'}
        return '[' + ', '.join('none' if i is None else 'some [' + ', '.join(cells[c] for c in i) + ']'
                               for i in sorted(r[0], key=lambda i: (i is not None, i or ''))) + ']'
    return f'''import Machine
import TM.DfaPairExit

/-! Two automata ({nl} states for the cells left of the head, {nr} for those right of it) and {len(conf)} situations. Written by
`python3 py/letters_set.py`; checked and used in `Letters.lean`. -/

namespace H154458.Letters

open TM TM.DfaPair

/-- The automaton for the cells left of the head. -/
def far : Dfa := ⟨{nl}, {wrap('#[' + ', '.join(map(str, ltab)) + ']')}⟩

/-- The automaton for the cells right of the head. -/
def near : Dfa := ⟨{nr}, {wrap('#[' + ', '.join(map(str, rtab)) + ']')}⟩

/-- The states before, and the cell read, for each state of `far`. -/
def farPreds : Array (List (Nat × Bool)) :=
  {table(ltab, nl)}

/-- The states before, and the cell read, for each state of `near`. -/
def nearPreds : Array (List (Nat × Bool)) :=
  {table(rtab, nr)}

/-- What a state of `near` knows: `none`, all cells so far are blank; `some a`, the cells after `a` would be a word. -/
def itemTable : Array (List (Option (List Bool))) :=
  {wrap('#[' + ', '.join(map(items, states)) + ']')}

/-- The situations, as the 1s of a number. -/
def bits : Nat :=
  {hex(bits)}

end H154458.Letters
'''


if __name__ == '__main__':
    M, K = (int(a) for a in sys.argv[1:3]) if len(sys.argv) > 2 else (4, 3)
    states, rtab, ltab = search(M, K)
    conf = closed_set(ltab, rtab)
    dead = len(states) - 1
    print('left states %d, right states %d, situations %d, of these %d without a letter form, halts %s' % (
        len(ltab) // 2, len(states), len(conf), sum(c[3] == dead for c in conf),
        sorted(c for c in conf if TRANS[c[0], c[1]] is None)))
    if len(sys.argv) < 3:
        here = os.path.dirname(os.path.abspath(__file__))
        with open(os.path.join(here, '..', 'lean', 'LettersSet.lean'), 'w') as f:
            f.write(lean(states, rtab, ltab, conf))
