"""A small regular-expression parser for cell words (Thompson NFA).

Syntax: `0`, `1`, `.` (either cell), concatenation, `|`, `*`, `+`, `?`, `{n}`, parentheses; spaces are ignored.
Example: `11(0(0|1)*)?` = two ones, then nothing or a word starting with 0.
"""


class NFA:
    def __init__(self):
        self.n = 0
        self.eps = {}
        self.tr = {}

    def new(self):
        self.n += 1
        return self.n - 1

    def add(self, s, a, t):
        if a is None:
            self.eps.setdefault(s, set()).add(t)
        else:
            self.tr.setdefault(s, set()).add((a, t))

    def close(self, S):
        S = set(S)
        fr = list(S)
        while fr:
            x = fr.pop()
            for y in self.eps.get(x, ()):
                if y not in S:
                    S.add(y)
                    fr.append(y)
        return S

    def step(self, S, a):
        return self.close({t for s in S for (b, t) in self.tr.get(s, ()) if b == a})


def parse(rx):
    rx = rx.replace(' ', '')
    nfa = NFA()
    pos = [0]

    def peek():
        return rx[pos[0]] if pos[0] < len(rx) else None

    def alt():
        s, t = cat()
        while peek() == '|':
            pos[0] += 1
            s2, t2 = cat()
            a, b = nfa.new(), nfa.new()
            nfa.add(a, None, s); nfa.add(a, None, s2); nfa.add(t, None, b); nfa.add(t2, None, b)
            s, t = a, b
        return s, t

    def cat():
        s = t = nfa.new()
        while peek() is not None and peek() not in '|)':
            s2, t2 = rep()
            nfa.add(t, None, s2)
            t = t2
        return s, t

    def rep():
        s, t = atom()
        while peek() is not None and peek() in '*+?{':
            c = peek()
            pos[0] += 1
            if c == '{':
                j = rx.index('}', pos[0])
                n = int(rx[pos[0]:j])
                pos[0] = j + 1
                # copy by re-parsing the atom text n times is awkward; build n copies via a saved substring
                raise ValueError('{n}: write the repeat out')
            a, b = nfa.new(), nfa.new()
            nfa.add(a, None, s); nfa.add(t, None, b)
            if c in '*?':
                nfa.add(a, None, b)
            if c in '*+':
                nfa.add(t, None, s)
            s, t = a, b
        return s, t

    def atom():
        c = peek()
        if c == '(':
            pos[0] += 1
            s, t = alt()
            assert peek() == ')', rx
            pos[0] += 1
            return s, t
        if c in ('0', '1', '.'):
            pos[0] += 1
            s, t = nfa.new(), nfa.new()
            for a in ('01' if c == '.' else c):
                nfa.add(s, a, t)
            return s, t
        raise ValueError(f'bad regex {rx!r} at {pos[0]}')

    s, t = alt()
    assert pos[0] == len(rx), rx
    return nfa, s, t


def prefixes(rx, k, then='0'):
    """The length-k prefixes of the infinite words `u x^ω` with u matching rx (then='0': blank tape after u,
    then='.': anything after u, then='_': the end of a list, written '_').  Returned as strings, first cell first."""
    nfa, s0, f = parse(rx)
    out = set()

    def go(S, tail, w):
        if len(w) == k:
            out.add(w)
            return
        fill = '_' if then == '_' else '0'
        for a in ('01_' if then == '_' else '01'):
            S2 = nfa.step(S, a) if (S and a != '_') else set()
            ok_tail = then == '.' or a == fill
            tail2 = tail and ok_tail
            if not tail2 and f in S:  # u may end here and the tail start
                tail2 = ok_tail
            if S2 or tail2:
                go(S2, tail2, w + a)

    go(nfa.close({s0}), False, '')
    return sorted(out)


def stack_edges(rx):
    """The stack language `rx W` (rx read from the head toward the wall) as edges from 'S' to 'F' for pds.poststar."""
    nfa, s0, f = parse(rx)
    S = 'S'
    edges = []
    # epsilon-free version: state set closure per NFA state
    reach = {}

    def node(x):
        return S if x == s0 else ('r', x)

    todo = [s0]
    seen = {s0}
    while todo:
        x = todo.pop()
        C = nfa.close({x})
        for y in C:
            for (a, z) in nfa.tr.get(y, ()):
                edges.append((node(x), a, node(z)))
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        if f in C:
            edges.append((node(x), 'W', 'F'))
    return edges


def rev_dfa(rx):
    """A complete DFA for the words of rx read from their last cell to their first: (delta, start, accepting).
    For a stack written head first, this reads it from the wall up."""
    nfa, s0, f = parse(rx)
    reps = {}
    rtr = {}
    for x, ys in nfa.eps.items():
        for y in ys:
            reps.setdefault(y, set()).add(x)
    for x, es in nfa.tr.items():
        for (a, y) in es:
            rtr.setdefault(y, set()).add((a, x))

    def close(S):
        S = set(S)
        fr = list(S)
        while fr:
            x = fr.pop()
            for y in reps.get(x, ()):
                if y not in S:
                    S.add(y)
                    fr.append(y)
        return frozenset(S)

    start = close({f})
    ids = {start: 0}
    delta = {}
    fr = [start]
    while fr:
        S = fr.pop()
        for a in '01':
            T = close({y for x in S for (b, y) in rtr.get(x, ()) if b == a})
            if T not in ids:
                ids[T] = len(ids)
                fr.append(T)
            delta[(ids[S], a)] = ids[T]
    acc = {i for S, i in ids.items() if s0 in S}
    return delta, 0, acc
