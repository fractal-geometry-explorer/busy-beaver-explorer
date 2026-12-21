"""Exact reachability (post*, Schwoon's saturation) for a Turing machine run against a wall, with the tape between
the wall and the head kept exactly as a pushdown stack and the tape on the other side cut to its nearest K cells.

Picture (the wall is on the left; use `Machine.mirror()` for a wall on the right):

    W  c_n ... c_1  [h]  d_1 d_2 ... d_K  ???

* the stack is `h c_1 ... c_n W` (head cell on top, bottom symbol W = the wall);
* the control is `(d, q)`: the machine state and the K cells after the head (`d` is a string with the
  **nearest cell last**, so a left move appends the written cell and drops the far end);
* a right move pops the nearest cell of `d` onto the stack, and the cell coming into view at the far end is
  either 0 or 1 (both explored: an over-approximation of every tape beyond the K cells);
* a left move from the cell next to the wall pops W: an **exit**, recorded with the new state.

The reachable configurations of this pushdown system form a regular set, computed exactly by post*.  So for every
start in a given family the results (exit states, halts, wall contacts) over-approximate what the machine can do.

Optional wall marking (`mark=True`): the stack cell next to the wall carries a mark, so a hook can see when the head
stands next to the wall (the Zone simulators need this); an optional stack DFA (`sdfa`) lets a hook test a regular
property of the whole stack.
"""
import itertools
from collections import defaultdict

ST = "ABCDEFGHIJ"
INFBLANK = True


class Machine:
    """A two-symbol machine in the standard text form (`1RB0RE_1LC0RA_...`); `rules[(q, '0'|'1')] = (w, 'L'|'R', q2)`,
    missing for a halting (`---`) transition."""

    def __init__(self, text, mirrored=False):
        self.text = text
        self.mirrored = mirrored
        self.states = ST[:len(text.split('_'))]
        self.rules = {}
        for qi, part in enumerate(text.split('_')):
            for s in range(2):
                t = part[3 * s:3 * s + 3]
                if t[0] in '01' and t[2] != '-':
                    mv = t[1]
                    if mirrored:
                        mv = 'L' if mv == 'R' else 'R'
                    self.rules[(ST[qi], str(s))] = (t[0], mv, t[2])

    def mirror(self):
        return Machine(self.text, not self.mirrored)


class Far:
    """The K cells after the head; `d[-1]` is the nearest.

    lit=True models a *list* of cells (as the Zone simulators keep them) rather than a tape: '_' marks the cells
    beyond the end of the list (read as 0, but a rule's context `u` must lie inside the list).  The '_' cells are
    always at the far end of the window; beyond a window that has none the list may go on or end."""

    def __init__(self, k, lit=False):
        assert k >= 1
        self.k = k
        self.lit = lit

    def push(self, d, a):  # a left move writes `a` just after the head
        return (d + a)[-self.k:]

    def pop(self, d):  # a right move: (new d, the cell that becomes the head cell), for every far-end value
        if self.lit:
            fill = '_' if d[0] == '_' else '01_'
            return [(c + d[:-1], d[-1]) for c in fill]
        return [(c + d[:-1], d[-1]) for c in '01']

    def blank(self):
        return ('_' if self.lit else '0') * self.k

    def is_blank(self, d):
        return self.lit and d[0] == '_' and '1' not in d

    def is_empty(self, d):
        return self.lit and d == '_' * self.k

    def any(self):
        if not self.lit:
            return [''.join(t) for t in itertools.product('01', repeat=self.k)]
        return ['_' * (self.k - n) + ''.join(t) for n in range(self.k + 1) for t in itertools.product('01', repeat=n)]


class FarDFA:
    """The K cells after the head (`window`, nearest last) and a state of a complete DFA reading the rest of that
    side **from the far end inward** (the far end is blank tape: the start state `s0` satisfies delta(s0, 0) = s0).
    A left move pushes the far-most window cell into the DFA (a forward step); a right move takes a cell out of it
    (every predecessor).  Sound for any DFA; built here from a regular expression describing the side (nearest cell
    first, then blank), which only decides how precise it is.  `d = (window, state)`."""

    def __init__(self, k, rx, lit=False):
        import regex
        self.k = k
        nfa, s0, f = regex.parse(rx)
        # reversed NFA: read from the far end inward; z = the blank tape beyond
        rev_eps = defaultdict(set)
        rev_tr = defaultdict(set)
        for x, ys in nfa.eps.items():
            for y in ys:
                rev_eps[y].add(x)
        for x, es in nfa.tr.items():
            for (a, y) in es:
                rev_tr[y].add((a, x))
        Z = 'z'
        rev_tr[Z].add(('0', Z))
        rev_eps[Z].add(f)

        def close(S):
            S = set(S)
            fr = list(S)
            while fr:
                x = fr.pop()
                for y in rev_eps.get(x, ()):
                    if y not in S:
                        S.add(y)
                        fr.append(y)
            return frozenset(S)

        def step(S, a):
            return close({y for x in S for (b, y) in rev_tr.get(x, ()) if b == a})

        self.lit = lit
        if lit:
            # a list: reading from its end inward starts at the end state E ('_' loops on it), without blank tape
            E0 = close({f})
            ids = {'end': 0}
            delta = {(0, '_'): 0}
            fr = ['end']
            while fr:
                S = fr.pop()
                for a in '01':
                    T = step(E0 if S == 'end' else S, a)
                    if T not in ids:
                        ids[T] = len(ids)
                        fr.append(T)
                    delta[(ids[S], a)] = ids[T]
            ids_sets = {v: (E0 if k == 'end' else k) for k, v in ids.items()}
            self.E = 0
        else:
            S0 = close({Z})
            while True:
                S1 = S0 | step(S0, '0')
                if S1 == S0:
                    break
                S0 = S1
            # state 0 = 'blank so far' (only zeros); it behaves like the set S0 but is kept apart, so that a hook
            # can be sure the side is blank (`is_blank`)
            BL = 'blank'
            ids = {BL: 0}
            delta = {}
            fr = [BL]
            while fr:
                S = fr.pop()
                for a in '01':
                    if S == BL:
                        T = BL if a == '0' else step(S0, a)
                    else:
                        T = step(S, a)
                    if T not in ids:
                        ids[T] = len(ids)
                        fr.append(T)
                    delta[(ids[S], a)] = ids[T]
            ids_sets = {v: (S0 if k == BL else k) for k, v in ids.items()}
        self.delta = delta
        self.nstates = len(ids)
        self.s0 = 0
        self.pre = defaultdict(list)
        for (x, a), y in delta.items():
            self.pre[y].append((x, a))
        self.accepting = {i for i, S in ids_sets.items() if s0 in S}  # whole side matched the expression

    def is_blank(self, d):
        """Certainly blank: the window is zeros and the rest has only ever held zeros."""
        return not self.lit and d[1] == 0 and '1' not in d[0]

    def is_empty(self, d):
        return self.lit and d[1] == self.E and d[0] == '_' * self.k

    def push(self, d, a):
        w, s = d
        w2 = w + a
        return (w2[-self.k:], self.delta[(s, w2[0])] if len(w2) > self.k else s)

    def pop(self, d):
        w, s = d
        return [((c + w[:-1], s1), w[-1]) for (s1, c) in self.pre[s]]

    def blank(self):
        return ('_' * self.k, self.E) if self.lit else ('0' * self.k, self.s0)

    def any(self):
        """Every (window, state): the side may be anything."""
        if self.lit:
            out = []
            for n in range(self.k + 1):
                for t in itertools.product('01', repeat=n):
                    w = '_' * (self.k - n) + ''.join(t)
                    out += [(w, self.E)] if n < self.k else [(w, s) for s in range(self.nstates)]
            return out
        return [(''.join(t), s) for t in itertools.product('01', repeat=self.k) for s in range(self.nstates)]


def window(d):
    return d if isinstance(d, str) else d[0]


def stack_nfa(words_or_edges, mark=False, sdfa=None):
    """A stack language as an NFA from 'S' to 'F'.  Given a list of words (strings over 0/1, head cell first, the
    wall W implied at the end) or a list of edges `(src, sym, dst)` already ending with a W edge into 'F'.

    With `mark` or `sdfa` the symbols become triples `(bit, marked, sb)`: `marked` for the cell next to the wall,
    `sb` the state of the stack DFA `sdfa = (delta, start)` (reading the stack from the wall up) on the cells below
    this one (None without sdfa)."""
    if words_or_edges and isinstance(words_or_edges[0], str):
        edges = []
        for i, w in enumerate(words_or_edges):
            prev = 'S'
            for j, a in enumerate(w + 'W'):
                nxt = 'F' if j == len(w) else ('w', i, j)
                edges.append((prev, a, nxt))
                prev = nxt
    else:
        edges = list(words_or_edges)
    if not mark and sdfa is None:
        return edges
    wout = {s for (s, a, t) in edges if a == 'W'}
    delta, start = sdfa if sdfa else ({}, None)
    nxt = (lambda x, a: delta[(x, '0' if a == '_' else a)]) if sdfa else (lambda x, a: None)
    # valid (state, x): from `state` the rest of the stack down to the wall can read (bottom up) into x
    into = defaultdict(list)
    for (s, a, t) in edges:
        if a != 'W':
            into[t].append((s, a))
    valid = {(s, start) for s in wout}
    fr = list(valid)
    while fr:
        t, x = fr.pop()
        for (s, a) in into.get(t, ()):
            y = (s, nxt(x, a))
            if y not in valid:
                valid.add(y)
                fr.append(y)
    out = []
    node = lambda s, x: 'S' if s == 'S' else ('p', s, x)  # noqa: E731
    for (s, a, t) in edges:
        if a == 'W':
            if (s, start) in valid:
                out.append((node(s, start), 'W', 'F'))
            continue
        for (t2, x) in valid:
            if t2 != t:
                continue
            if (s, nxt(x, a)) not in valid:
                continue
            # a cell is next to the wall iff the rest of the stack below it is empty: the W edge from t
            if mark and t in wout:
                out.append((node(s, nxt(x, a)), (a, True, x), ('wall', t)))
            other = any(b != 'W' for (s2, b, t3) in edges if s2 == t)
            if other or not mark:
                out.append((node(s, nxt(x, a)), (a, False, x), node(t, x)))
    if mark:
        for t in wout:
            out.append((('wall', t), 'W', 'F'))
    return out


def poststar(m, k, starts, mark=False, wall_hook=None, exit_hook=None, far=None, hook=None, sdfa=None,
             virtual_head=True):
    """post* of the start family.

    starts: list of `(q, ds, edges)`: machine state, the list of K-cell words `d` it may start with, and the stack
    language (`stack_nfa`).  Returns `(rel, events, halts)`: the saturated automaton (triples `(src, sym, dst)`,
    sym None = epsilon; control states are `('c', d, q)`), the events seen (`{name: set of (d, q, ...)}`), and the
    `(d, q)` pairs where a halting transition is reachable.

    wall_hook(q, bit, d) -> (go_on, event or None): called (with `mark`) when the head stands next to the wall,
    before the step; `go_on=False` stops the run there.  exit_hook(q, d) -> event: called when the head steps onto
    the wall (default: the event is `'exit ' + q`).  far: the abstraction of the far side (default `Far(k)`; a
    `FarDFA` makes `d` a pair (window, DFA state)).

    With `mark` or `sdfa` the stack symbols are triples `(bit, marked, sb)` (see `stack_nfa`) and
    hook(q, bit, marked, sa, d) -> go_on is called before every step (sa = the stack DFA's state on the whole
    stack, head cell included; None without sdfa).  `wall_hook` is the older form, called only when marked.

    With a list far side (`Far(k, lit=True)`) the head may stand beyond the end of the list: its cell is '_' (read
    as 0) while `virtual_head`, else it becomes a 0 of the stack.
    """
    rich = mark or sdfa is not None
    sdelta = sdfa[0] if sdfa else None
    far = far or Far(k)
    events = defaultdict(set)
    halts = set()
    rc = {}

    def rules(p, g):
        key = (p, g)
        if key in rc:
            return rc[key]
        out = []
        if p[0] == 't':  # intermediate state of a two-symbol push from an empty-looking top (unused here)
            rc[key] = out
            return out
        _, d, q = p
        if g == 'W' and INFBLANK:
            out.append((('c', d, q), ('0', 'W')))
            rc[key] = out
            return out
        if g == 'W':
            ev = exit_hook(q, d) if exit_hook else 'exit ' + q
            if ev is not None:
                events[ev].add((d, q))
            rc[key] = out
            return out
        if rich:
            bit, marked, sb = g
        else:
            bit, marked, sb = g, False, None
        rbit = '0' if bit == '_' else bit
        if marked and wall_hook is not None:
            go_on, ev = wall_hook(q, bit, d)
            if ev is not None:
                events[ev].add((d, q, bit))
            if not go_on:
                rc[key] = out
                return out
        if hook is not None:
            sa = sdelta[(sb, rbit)] if sdelta else None
            if not hook(q, bit, marked, sa, d):
                rc[key] = out
                return out
        r = m.rules.get((q, rbit))
        if r is None:
            halts.add((d, q))
        else:
            w, mv, q2 = r
            if mv == 'L':
                out.append((('c', far.push(d, w), q2), ()))
            else:
                if rich:
                    ww = (w, marked, sb)
                    sw = sdelta[(sb, w)] if sdelta else None
                    for d1, a in far.pop(d):
                        if a == '_' and not virtual_head:
                            a = '0'
                        out.append((('c', d1, q2), ((a, False, sw), ww)))
                else:
                    for d1, a in far.pop(d):
                        if a == '_' and not virtual_head:
                            a = '0'
                        out.append((('c', d1, q2), (a, w)))
        rc[key] = out
        return out

    rel = set()
    relfrom = defaultdict(list)
    epsinto = defaultdict(list)
    work = []
    for si, (q0, ds, edges) in enumerate(starts):
        for (src, sym, dst) in edges:
            src2 = src if src != 'S' else None
            dst2 = ('s', si, dst) if dst != 'F' else 'F'
            if src2 is None:
                for d0 in ds:
                    work.append((('c', d0, q0), sym, dst2))
            else:
                work.append((('s', si, src2), sym, dst2))

    def addrel(t):
        rel.add(t)
        relfrom[t[0]].append((t[1], t[2]))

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
        if g is not None:
            for (p2, w) in rules(p, g):
                if len(w) == 0:
                    work.append((p2, None, q))
                elif len(w) == 1:
                    work.append((p2, w[0], q))
                else:
                    mid = ('m', p2, w[0])
                    work.append((p2, w[0], mid))
                    if (mid, w[1], q) not in rel:
                        addrel((mid, w[1], q))
                        for pp in epsinto.get(mid, []):
                            work.append((pp, w[1], q))
        else:
            if p not in epsinto[q]:
                epsinto[q].append(p)
            for (g2, q2) in list(relfrom.get(q, [])):
                work.append((p, g2, q2))
    return rel, dict(events), halts


def check_closed(m, k, starts, rel, allowed_exits, allow_halt):
    """Independent re-check of a plain (unmarked) post* result, using only `rel`: every start is accepted, every
    machine step maps accepted configurations to accepted ones, wall exits only into `allowed_exits`, and no halt
    unless `allow_halt`.  Returns (number of checks, list of failures)."""
    far = Far(k)
    eps = defaultdict(set)
    tr = defaultdict(set)
    for (p, g, q) in rel:
        if g is None:
            eps[p].add(q)
        else:
            tr[p].add((g, q))
    memo = {}

    def ecl(x):
        if x in memo:
            return memo[x]
        S = {x}
        fr = [x]
        while fr:
            y = fr.pop()
            for z in eps.get(y, ()):
                if z not in S:
                    S.add(z)
                    fr.append(z)
        memo[x] = S
        return S

    def steps(x, g):
        out = set()
        for y in ecl(x):
            for (h, z) in tr.get(y, ()):
                if h == g:
                    out |= ecl(z)
        return out

    def acc_word(x, w):
        S = ecl(x)
        for a in w:
            S = set().union(*[steps(y, a) for y in S]) if S else set()
        return 'F' in S

    bad = []
    n = 0
    for (q0, ds, edges) in starts:
        words = nfa_words(edges)
        if words is None:
            continue
        for d0 in ds:
            for w in words:
                n += 1
                if not acc_word(('c', d0, q0), w + 'W'):
                    bad.append(('start', q0, d0, w))
    controls = {p for (p, g, q) in rel if p[0] == 'c'}
    for p in controls:
        _, d, q = p
        for g in '01W':
            X = steps(p, g)
            if not X:
                continue
            if g == 'W':
                n += 1
                if q not in allowed_exits:
                    bad.append(('exit', q, d))
                continue
            r = m.rules.get((q, g))
            if r is None:
                n += 1
                if not allow_halt:
                    bad.append(('halt', q, d))
                continue
            w, mv, q2 = r
            if mv == 'L':
                E = ecl(('c', far.push(d, w), q2))
                for x in X:
                    n += 1
                    if x not in E:
                        bad.append(('L', p, g, x))
            else:
                for d1, a in far.pop(d):
                    S1 = steps(('c', d1, q2), a)
                    Y = set().union(*[steps(y, w) for y in S1]) if S1 else set()
                    for x in X:
                        n += 1
                        if x not in Y:
                            bad.append(('R', p, g, x))
    return n, bad


def nfa_words(edges, limit=10000):
    """The words (without the final W) of a finite stack language, or None if it is infinite or too big."""
    out = defaultdict(list)
    for (s, a, t) in edges:
        out[s].append((a, t))
    color = {}

    def cyclic(s):
        color[s] = 1
        for (a, t) in out.get(s, []):
            c = color.get(t, 0)
            if c == 1 or (c == 0 and cyclic(t)):
                return True
        color[s] = 2
        return False

    if cyclic('S'):
        return None
    words = []
    stack = [('S', '', 0)]
    while stack:
        s, w, depth = stack.pop()
        if depth > 10000 or len(words) > limit:
            return None
        for (a, t) in out.get(s, []):
            if a == 'W':
                if t == 'F':
                    words.append(w)
            else:
                stack.append((t, w + (a[0] if isinstance(a, tuple) else a), depth + 1))
    return sorted(set(words))


