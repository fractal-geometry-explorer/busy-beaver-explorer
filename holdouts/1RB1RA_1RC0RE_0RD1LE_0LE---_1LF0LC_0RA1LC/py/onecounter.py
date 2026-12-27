#!/usr/bin/env python3
"""Two tokens and their distance as a one-counter system, checked exactly with post* (item 16 of the 21 December
brainstorm).  Model of 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC (bbchallenge 23160) on top of `stack.py`.

A trip-start word (`c`, `M`, see decode/STACK.md) is mostly copies of X = `1 3` cut by short separators: the plain
separator `1 4` (a *wall*) and the fronts `3 1`, `1 1`, `3`, `1` (and rarer words).  Here two separators `w1`, `w2`
stand alone in a long run of X:

    c  X^A  w1  X^g  w2  X^B  ...        A, B large

and one trip is `pass_map`.  After the trip the word is parsed again; if it has the same shape the new state is
(c', w1', w2') with the new gap g'.  A and B are put back to their large values (the pair is *isolated*: nothing
else within reach), which `isolation` checks is harmless.

For g >= G0 a trip changes g by a constant that depends only on (c, w1, w2): `pass_map` is a finite transducer
with one element of delay, and inside a run of X its state is the same at every X, so the gap's interior is
copied (shifted) and only the ends move.  `big` measures that constant on g = G0 .. G0+K-1 and two settings of
(A, B) and refuses a state where they disagree.  Below G0 every gap is run exactly.  `generic.py`
(tools/py/pdsexit) turns that into a pushdown system with the counter on the stack and computes post* for every
start gap at once.

    python3 onecounter.py            # the rule table, post* from every pair state and every gap, the events
"""
import os
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
from stack import pass_map          # noqa: E402
import generic                      # noqa: E402

X = [1, 3]
G0 = 6
K = 24
A0 = B0 = 40


def parse(M):
    """[g0, s1, g1, s2, ...]: maximal runs of X (counts) and the separator words between them."""
    out = []
    i, n, g, sep = 0, len(M), 0, []
    while i < n:
        if i + 1 < n and M[i] == 1 and M[i + 1] == 3:
            if sep:
                out.append(''.join(map(str, sep)))
                sep = []
            g += 1
            i += 2
        else:
            if not sep:
                out.append(g)
                g = 0
            sep.append(M[i])
            i += 1
    out.append(''.join(map(str, sep)) if sep else g)
    return out


def trip(c, toks, A=A0, B=B0):
    """One trip of `c X^A t0 X^g1 t1 ... X^B`; returns 'HALT', ('LEFT', ...) if the left run was touched,
    or (c', tokens') with the far run cut off."""
    M = X * A
    for i, t in enumerate(toks):
        M = M + ([int(ch) for ch in t] if i % 2 == 0 else X * t)
    M = M + X * B
    r = pass_map(c, M)
    if r == 'HALT-BR':
        return 'HALT'
    c2, M2 = r
    P = parse(M2)
    if P[0] < A - 8:
        return ('LEFT', c2, P[:6])
    j = len(P)
    for i in range(2, len(P), 2):
        if P[i] >= B - 8:
            j = i
            break
    return c2, P[1:j]


def step(s, n):
    """s = (c, w1, w2) with gap n, or (c, w) for a single token (n is then 0 and unused)."""
    toks = [s[1], n, s[2]] if len(s) == 3 else [s[1]]
    r = trip(s[0], toks)
    name = '/'.join(map(str, s)) + (' gap %d' % n if len(s) == 3 else '')
    if r == 'HALT':
        return ('event', 'HALT from ' + name)
    if r[0] == 'LEFT':
        return ('event', 'left run touched from ' + name)
    c2, toks = r
    if len(toks) == 3:
        return ((c2, toks[0], toks[2]), toks[1])
    if len(toks) == 1:
        return ((c2, toks[0]), 0)
    return ('event', '%s -> c=%d %s' % (name, c2, ' '.join(map(str, toks)) or 'nothing'))


_big = {}


def big(s):
    if len(s) == 2:                 # a single token has no counter: n stays 0 < G0, `step` is used
        return ('event', 'unused')
    if s in _big:
        return _big[s]
    res = set()
    for g in range(G0, G0 + K):
        for (A, B) in ((A0, B0), (A0 + 16, B0 + 24)):
            r = trip(s[0], [s[1], g, s[2]], A, B)
            if r == 'HALT' or r[0] == 'LEFT' or len(r[1]) != 3:
                res.add(('bad', g))
                continue
            c2, (t1, g2, t2) = r
            res.add(((c2, t1, t2), g2 - g))
    _big[s] = next(iter(res)) if len(res) == 1 and 'bad' not in str(res) else ('event', 'not uniform: %s %s' % (s, sorted(map(str, res))[:3]))
    return _big[s]


def isolation(states, gaps=range(0, 20), near=(2, 3, 4)):
    """Does the pair's next state depend on A or B as long as both are at least min(near)?  Returns mismatches."""
    bad = []
    for s in states:
        for g in gaps:
            ref = trip(s[0], [s[1], g, s[2]])
            for A in near:
                for B in near:
                    r = trip(s[0], [s[1], g, s[2]], A + 0, B + 0)
                    # compare only the pair: tokens next to the cut ends may differ
                    if (ref == 'HALT') != (r == 'HALT') or (ref != 'HALT' and r != 'HALT' and ref[0] != 'LEFT' and r[0] != 'LEFT' and ref[1] != r[1]):
                        bad.append((s, g, A, B, ref, r))
    return bad


PAIRS = [(1, '31', '31'), (1, '31', '14'), (1, '14', '31'), (1, '3', '14'), (1, '14', '3'), (4, '11', '14'),
         (4, '1', '14'), (4, '14', '11'), (4, '14', '1'), (1, '14', '14'), (4, '14', '14')]


def main():
    rules = generic.counter_wrap(step, big, G0)
    starts = generic.counter_starts(PAIRS, 0, G0)
    rel, events = generic.poststar(rules, starts)
    ctrl = [p for p in generic.reachable_controls(rel) if not (isinstance(p[0], tuple) and p[0][0] in ('push', 'pop'))]
    states = sorted({p[0] for p in ctrl}, key=repr)
    singles = [s for s in states if len(s) == 2]
    states = [s for s in states if len(s) == 3]
    print('post*: %d transitions, %d pair states and %d single-token states reached' % (len(rel), len(states), len(singles)))
    print('single tokens: ' + ' '.join('c=%d %s' % s for s in singles))
    print('\nlarge-gap rules (every g >= %d):' % G0)
    for s in states:
        b = big(s)
        print('  c=%d %-5s X^g %-5s ->  c=%d %-5s X^(g%+d) %-5s' % (s[0], s[1], s[2], b[0][0], b[0][1], b[1], b[0][2])
              if b[0] != 'event' else '  %s: %s' % (s, b[1]))
    print('\nevents reachable (the pair stops being a pair), with the gaps they come from:')
    for name in sorted(events):
        print('  ' + name)
    n, bad = generic.check_closed(rules, starts, rel, ['X', '_'])
    print('\nindependent check of the post* automaton: %d checks, %d failures' % (n, len(bad)))
    vals = generic.counter_values(rel, G0)
    lo = {s: v[0] for s, v in vals.items()}
    print('smallest gap reached per state:', min(lo.values()) if lo else None)
    return rel, events


if __name__ == '__main__':
    main()


def norm(toks):
    """The token list as `parse` reads it back (two tokens at gap 0 read as one word)."""
    M = X * 3
    for i, t in enumerate(toks):
        M = M + ([int(ch) for ch in t] if i % 2 == 0 else X * t)
    return parse(M + X * 3)[1:-1]


def isolation2(states, gaps=range(0, 16), radius=3, right=('14', '31', '11', '3', '1'), left=('14',)):
    """Put another token at distance a >= radius on the left (a wall, so the trip still arrives) and at distance
    b >= radius on the right, and compare the pair's next (c, w1, gap, w2) with the isolated pair.  Mismatches."""
    bad = []
    for s in states:
        for g in gaps:
            ref = trip(s[0], [s[1], g, s[2]])
            if ref == 'HALT' or ref[0] == 'LEFT':
                continue
            for a in range(radius, radius + 4):
                for b in range(radius, radius + 4):
                    for lt in left:
                        for rt in right:
                            r = trip(s[0], [lt, a, s[1], g, s[2], b, rt])
                            if r == 'HALT' or r[0] == 'LEFT':
                                bad.append((s, g, a, b, lt, rt, r))
                                continue
                            t = r[1]
                            # drop the left token: find s1' position by matching the reference shape
                            # the trip arrives at w1 (isolated result) or stops before it (pair unchanged)
                            ok = any(t[i:i + len(want)] == want for want in (ref[1], norm([s[1], g, s[2]]))
                                     for i in range(2, len(t), 2))
                            if not ok:
                                bad.append((s, g, a, b, lt, rt, ref, r))
    return bad
