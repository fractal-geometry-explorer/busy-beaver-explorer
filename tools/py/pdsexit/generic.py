"""post* (Schwoon's saturation) for any pushdown system given by a rule function, and a one-counter front end.

`pds.py` builds its rules from a Turing machine next to a wall.  This module takes the rules from a function
instead, so the same exact reachability serves models that are not a raw machine: for example a pair of tokens
whose distance is a counter (`holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/py/onecounter.py`).

A pushdown system here: control states `p` (any hashable), stack symbols (any hashable), and
`rules(p, g) -> list of (p2, w)` with `w` a tuple of at most two symbols, `w[0]` the new top.  A rule may also be
`('event', name)` in place of `(p2, w)`: the configuration stops there and `name` is recorded.

`poststar(rules, starts)`: `starts` is a list of `(p, edges)`, each an NFA from 'S' to 'F' over stack symbols (top
first) for the stacks that control `p` starts with.  Starts that pass the same list object share its states.  Returns `(rel, events)`: the saturated automaton (triples
`(src, sym, dst)`, sym None = epsilon; control states are `('c', p)`) and `{name: set of (p, top symbol)}`.

`check_closed(rules, starts, rel)` re-checks the result from the automaton alone: every start is accepted and
every rule maps accepted configurations to accepted ones.  `reachable_controls(rel)` lists the control states
with a non-empty stack language.
"""
from collections import defaultdict


def poststar(rules, starts):
    events = defaultdict(set)
    rc = {}

    def rl(p, g):
        key = (p, g)
        if key not in rc:
            out = []
            for r in rules(p, g):
                if r[0] == 'event':
                    events[r[1]].add((p, g))
                else:
                    out.append(r)
            rc[key] = out
        return rc[key]

    rel = set()
    relfrom = defaultdict(list)
    epsinto = defaultdict(list)
    work = []

    def addrel(t):
        rel.add(t)
        relfrom[t[0]].append((t[1], t[2]))

    shared = {}
    for si0, (p0, edges) in enumerate(starts):
        # starts that pass the same edge list object share one copy of its states
        si = shared.setdefault(id(edges), si0)
        for (src, sym, dst) in edges:
            if si != si0 and src != 'S':
                continue                    # the shared copy already has these edges
            dst2 = 'F' if dst == 'F' else ('s', si, dst)
            if src == 'S':                  # the start state is the control; an edge back into S needs a copy
                work.append((('c', p0), sym, dst2))
                if any(d == 'S' for (_, _, d) in edges):
                    work.append((('s', si, 'S'), sym, dst2))
            else:
                work.append((('s', si, src), sym, dst2))
    while work:
        t = work.pop()
        if t in rel:
            continue
        addrel(t)
        p, g, q = t
        if p[0] != 'c':
            for pp in epsinto.get(p, []):
                work.append((pp, g, q))
            continue
        if g is None:
            if p not in epsinto[q]:
                epsinto[q].append(p)
            for (g2, q2) in list(relfrom.get(q, [])):
                work.append((p, g2, q2))
            continue
        for (p2, w) in rl(p[1], g):
            c2 = ('c', p2)
            if len(w) == 0:
                work.append((c2, None, q))
            elif len(w) == 1:
                work.append((c2, w[0], q))
            else:
                mid = ('m', p2, w[0])
                work.append((c2, w[0], mid))
                if (mid, w[1], q) not in rel:
                    addrel((mid, w[1], q))
                    for pp in epsinto.get(mid, []):
                        work.append((pp, w[1], q))
    return rel, dict(events)


def _index(rel):
    eps = defaultdict(set)
    tr = defaultdict(set)
    for (p, g, q) in rel:
        if g is None:
            eps[p].add(q)
        else:
            tr[p].add((g, q))
    memo = {}

    def ecl(x):
        if x not in memo:
            S = {x}
            fr = [x]
            while fr:
                y = fr.pop()
                for z in eps.get(y, ()):
                    if z not in S:
                        S.add(z)
                        fr.append(z)
            memo[x] = S
        return memo[x]

    def steps(x, g):
        out = set()
        for y in ecl(x):
            for (h, z) in tr.get(y, ()):
                if h == g:
                    out |= ecl(z)
        return out
    return tr, ecl, steps


def reachable_controls(rel):
    return sorted({p[1] for (p, g, q) in rel if p[0] == 'c'}, key=repr)


def check_closed(rules, starts, rel, symbols):
    """Independent re-check: each start edge set is contained in the language of its control (checked on the
    start NFA by a product search), and for every control p, symbol g read on top in some accepted stack, every
    rule (p, g) -> (p2, w) leads into accepted stacks: the states reachable from p by g are reachable from p2 by w.
    Events are allowed (they stop the run).  Returns (checks, failures)."""
    tr, ecl, steps = _index(rel)
    bad = []
    n = 0
    # starts: the start NFA (deterministic) against the subset construction of the automaton from ('c', p0)
    for (p0, edges) in starts:
        out = defaultdict(list)
        for (s, a, t) in edges:
            out[s].append((a, t))
        if any(len({t for (a2, t) in out[s] if a2 == a}) > 1 for s in out for (a, _) in out[s]):
            bad.append(('start NFA not deterministic', p0))
            continue
        start = ('S', frozenset(ecl(('c', p0))))
        seen = {start}
        fr = [start]
        while fr:
            s, X = fr.pop()
            n += 1
            if s == 'F' and 'F' not in X:
                bad.append(('start', p0))
            for (a, t) in out.get(s, ()):
                Y = frozenset(set().union(*[steps(x, a) for x in X])) if X else frozenset()
                if (t, Y) not in seen:
                    seen.add((t, Y))
                    fr.append((t, Y))
    controls = {p for (p, g, q) in rel if p[0] == 'c'}
    for p in controls:
        for g in symbols:
            X = steps(p, g)
            if not X:
                continue
            for r in rules(p[1], g):
                if r[0] == 'event':
                    continue
                p2, w = r
                S = ecl(('c', p2))
                for a in w:
                    S = set().union(*[steps(y, a) for y in S]) if S else set()
                for x in X:
                    n += 1
                    if x not in S:
                        bad.append(('rule', p[1], g, r, x))
    return n, bad


# ---- one-counter systems ------------------------------------------------------------------------------------
# A one-counter system: control states `s`, a counter n >= 0, and a step function `step(s, n)` that returns
# ('event', name) or (s2, n2).  It is turned into a pushdown system that keeps n exactly: the control carries
# k = min(n, G0) and the stack holds X^(n - G0) then the bottom '_'.  For n >= G0 the step must be uniform:
# `big(s)` gives (s2, delta) valid for every n >= G0 (the caller proves or checks that), so the stack is only
# touched at its top.  Below G0 `step` is evaluated exactly.


def counter_rules(step, big, G0):
    def rules(p, g):
        s, k = p
        if k < G0:
            assert g == '_'
            r = step(s, k)
            if r[0] == 'event':
                return [r]
            s2, n2 = r
            if n2 < G0:
                return [((s2, n2), ('_',))]
            return _push(s2, G0, n2 - G0, ('_',))
        r = big(s)
        if r[0] == 'event':
            return [r]
        s2, d = r
        if g == '_':                       # n = G0 exactly
            n2 = G0 + d
            if n2 < G0:
                return [((s2, n2), ('_',))]
            return _push(s2, G0, n2 - G0, ('_',))
        # n > G0: the top is one X of the n - G0
        if d >= 0:
            return _push(s2, G0, d + 1, ('X',), top_is_x=True)
        if d == -1:
            return [((s2, G0), ())]
        return [((('pop', s2, d + 1), G0), ())]
    return rules


def _push(s2, G0, m, base, top_is_x=False):
    """Rules writing X^m on top of `base` (one symbol)."""
    if top_is_x:
        # replace the top X by X^m (m >= 1)
        m -= 1
        base = ('X',)
        if m == 0:
            return [((s2, G0), base)]
    if m == 0:
        return [((s2, G0), base)]
    if m == 1:
        return [((s2, G0), ('X',) + base)]
    return [((('push', s2, m - 1), G0), ('X',) + base)]


def counter_wrap(step, big, G0):
    """Rules for counter_rules plus the helper controls for pushes of more than one X and pops of more than one."""
    base = counter_rules(step, big, G0)

    def rules(p, g):
        s, k = p
        if isinstance(s, tuple) and s and s[0] == 'push':
            _, s2, m = s
            if m == 1:
                return [((s2, G0), ('X', g))]
            return [((('push', s2, m - 1), G0), ('X', g))]
        if isinstance(s, tuple) and s and s[0] == 'pop':
            _, s2, d = s                       # d < 0 more X to remove; g is the current top
            if g == '_':                       # n reached G0: continue below G0 exactly
                return [((s2, G0 + d), ('_',))]
            if d == -1:
                return [((s2, G0), ())]
            return [((('pop', s2, d + 1), G0), ())]
        return base(p, g)
    return rules


def counter_starts(states, nmin, G0):
    """Starts: every state in `states` with every counter value n >= nmin."""
    out = []
    for s in states:
        for k in range(nmin, G0):
            out.append(((s, k), [('S', '_', 'F')]))
        out.append(((s, G0), [('S', 'X', 'S'), ('S', '_', 'F')]))
    return out


def counter_values(rel, G0, limit=40):
    """{state: sorted list of counter values (exact below G0, then G0 + stack lengths up to limit)}"""
    tr, ecl, steps = _index(rel)
    vals = defaultdict(set)
    for p in {p for (p, g, q) in rel if p[0] == 'c'}:
        s, k = p[1]
        if isinstance(s, tuple) and s and s[0] in ('push', 'pop'):
            continue
        S = ecl(p)
        for j in range(limit + 1):
            if any('F' in steps(x, '_') for x in S):
                vals[s].add(k + j if k == G0 else k)
            if k < G0:
                break
            S = set().union(*[steps(x, 'X') for x in S]) if S else set()
            if not S:
                break
    return {s: sorted(v) for s, v in vals.items()}
