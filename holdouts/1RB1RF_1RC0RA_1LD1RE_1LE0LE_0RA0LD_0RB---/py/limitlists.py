#!/usr/bin/env python3
"""The step from one list of counts to the next when all counts are huge (README, "Lists that start large, ...").

Only the size of a count matters then, up to a constant: a count passed by k digits is divided by 3^k. Which remainder a digit is
left with is not known, so all three are followed. Sizes are written as exponents relative to the last count T: -1 means T/3.

  limitlists.py halts CELLS     every state of up to CELLS cells: can a huge count followed by R, D or F halt there?
  limitlists.py runs SEC        ends of the list with counts >= T/3, all remainders allowed: how long do the runs of equal counts get?
"""
import itertools, sys, time
from functools import lru_cache

PRE = {'e': '', 'F': '0', 'G': '00', 'D': '001', 'R': '1', 'P': '10', 'Q': '100', 'W': '1001'}
INV = {v: k for k, v in PRE.items()}
RULES = [("000", "001", ""), ("0011", "0010", ""), ("01", "01", "e"), ("0010", "0001", "e"), ("1000", "0101", "e"),
         ("101", "01", "eR"), ("10011", "01000", ""), ("10010", "01", "eD")]
DIGITS = ('0001', '0011', '0010')


class Halt(Exception):
    pass


def one(letter, w, out):
    """send one letter through the cells w; letters handed on go to out"""
    p, i = PRE[letter], 0
    while True:
        for a, b, more in RULES:
            if p == a:
                rest = w[i:]
                for c in more:
                    rest = one(c, rest, out)
                return b + rest
        if p[:2] == '11':
            raise Halt
        if i == len(w):
            out.append(INV[p])
            return ''
        p += w[i]
        i += 1


def tokens(w):
    t, i = '', 0
    while i < len(w):
        if w[i:i + 2] == '01':
            t, i = t + 's', i + 2
        elif w[i:i + 4] in DIGITS:
            t, i = t + 'd', i + 4
        else:
            return None
    return t


@lru_cache(None)
def block(w, E):
    """a huge count, then E, at the cells w: set of (letters handed on early, digits passed, letters handed on at the end, new cells)"""
    early = []
    for _ in range(3000):
        if tokens(w) is not None:
            break
        out = []
        w = one('e', w, out)
        early += [c for c in out if c != 'e']
    else:
        raise RuntimeError(w)
    t, res = tokens(w), set()
    for ds in itertools.product(DIGITS, repeat=t.count('d')):
        it, out = iter(ds), []
        w2 = one(E, ''.join('01' if c == 's' else next(it) for c in t), out)
        res.add((tuple(early), t.count('d'), tuple(c for c in out if c != 'e'), w2))
    return res


def halts(cells):
    seen, todo = {'0000'}, ['0000']
    while todo:
        w = todo.pop()
        for E in 'RDF':
            for *_, w2 in block(w, E):  # raises Halt if a halt is possible
                if w2 not in seen and len(w2) <= cells:
                    seen.add(w2)
                    todo.append(w2)
    print(f'{len(seen)} states of up to {cells} cells, letters R, D, F: no halt behind a huge count')


NONE = -99


def feed(cfgs, x, E):
    res = set()
    for w, acc, out in cfgs:
        for early, k, late, w2 in block(w, E):
            a, o = acc, out
            for c in early:
                o, a = o + ((a, c),), NONE
            a = max(a, x - k)
            for c in late:
                o, a = o + ((a, c),), NONE
            res.add((w2, a, o))
    return res


def end(o):
    """the end of the list with counts >= T/3, without the block (T,R) that repeats for ever"""
    o = list(o)
    while o and o[-1] == (0, 'R'):
        o.pop()
    i = len(o)
    while i and o[i - 1][0] >= -1:
        i -= 1
    return tuple(o[i:])


def after(s):
    cfgs, res = {('0' * n, NONE, ()) for n in (1, 2, 3, 4)}, set()
    for x, E in s:
        cfgs = feed(cfgs, x, E)
    while cfgs:
        rest = set()
        for w, a, o in cfgs:
            if a == NONE and block(w, 'R') == {((), 0, ('R',), w)}:
                res.add(end(o))
            else:
                rest.add((w, a, o))
        cfgs = feed(rest, 0, 'R')
    return res


def runs(sec):
    seen, new, level, t0 = {()}, [()], 0, time.time()
    while new and time.time() - t0 < sec:
        new = [t for t in {t for s in new for t in after(s)} if t not in seen]
        seen.update(new)
        level += 1
        if level in (1, 2, 3, 4, 5, 10, 20, 50, 100, 200, 500):
            print(f'after {level} steps: {len(seen)} ends, longest run of counts T/3: {max(map(len, seen))}', flush=True)
    print('closed' if not new else f'not closed after {level} steps')


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else ''
    if mode == 'halts':
        halts(int(sys.argv[2]) if len(sys.argv) > 2 else 14)
    elif mode == 'runs':
        runs(float(sys.argv[2]) if len(sys.argv) > 2 else 20)
    else:
        sys.exit(__doc__)
