"""Backward automata for the trip map of py/stack.py: the words c M that halt within t trips.

A trip reads the word from left to right with finitely many states, so the words whose image lies in a given regular
set form a regular set again, with a deterministic automaton (reader state, state of the given automaton on what has
been written). Starting from the words that halt in their first trip, one step back at a time, this prints the
smallest automaton for "halts within t trips, or gets an entry above MAX or a pending value above 12".

  python3 backward.py T MAX      e.g. 14 4 (30 s); also checks each automaton against direct trips on random words
"""
import os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'py'))
import stack  # noqa: E402

PMAX = 12
BAD, END, START, COPY = 'bad', 'end', ('start',), ('copy',)


def block(x, p):
    """(entries written for a run entry x with pending value p, new pending value)"""
    if x == 1:
        return (), p + 3
    b = stack.fl_block(x); b[0] += p
    return tuple(b), 2


def read(s, a):
    """One reader step on entry a (None: end of the word). Returns (written, next state), or BAD for a halt.

    run p x: a run entry x is held back, pending p. half p: a 1 was read, its partner comes next.
    z1, z2 p x: one or two 0s were read at a pair start. copy: the trip has turned, the rest is unchanged."""
    k = s[0]
    if k == 'start':
        return ((), ('run', 0, a)) if a else ((), END)
    if k == 'copy':
        return ((), END) if a is None else ((a,), COPY)
    p = s[1]
    if k == 'half':
        if a is not None:
            return (), ('run', p, a + 1)
        x = 1
    else:
        x = s[2]
    if k == 'z2' and a:
        return BAD
    if a is None or k == 'z2':                    # 0 0 0: turn at the blank
        o, p = block(x + 1, p)
        return o + (1 + p,), END if a is None else COPY
    if k == 'run' and a == 0:
        return (), ('z1', p, x)
    if k == 'z1':
        if a == 0:
            return (), ('z2', p, x)
        o, p = block(x + 3, p)                    # 0 c: turn, c stays
        return o + (a,), COPY
    o, p = block(x, p)
    return (o, ('half', p)) if a == 1 else (o + (1 + p, a - 2), COPY)


def minimize(D, acc):
    cls, k = [i in acc for i in range(len(D))], 0
    while True:
        sig = {}
        cls = [sig.setdefault((cls[i],) + tuple(cls[j] for j in d), len(sig)) for i, d in enumerate(D)]
        if len(sig) == k:
            break
        k = len(sig)
    rep = {}
    for i, c in enumerate(cls):
        rep.setdefault(c, i)
    num, order, out = {cls[0]: 0}, [cls[0]], []
    for c in order:
        row = []
        for j in D[rep[c]]:
            if cls[j] not in num:
                num[cls[j]] = len(order); order.append(cls[j])
            row.append(num[cls[j]])
        out.append(row)
    return out, {num[c] for c in order if rep[c] in acc}


def back(B, acc, top):
    """Automaton of: in B, or halts now, or one trip leads into B."""
    def go(b, o):
        for x in o:
            if x > top:
                return None
            b = B[b][x]
        return b
    first = (START, 0, 0)
    num, order, D, A = {first: 0}, [first], [], set()
    for i, q in enumerate(order):
        if q in (BAD, 'dead'):
            D.append([i] * (top + 1))
            if q == BAD:
                A.add(i)
            continue
        s, b, own = q
        if own in acc:
            A.add(i)
        if s != START:
            e = go(b, read(s, None)[0])
            if e is None or e in acc:
                A.add(i)
        row = []
        for a in range(top + 1):
            r = read(s, a)
            if r == BAD:
                y = BAD
            elif r[1] == END:
                y = 'dead'                         # a word cannot start with 0
            else:
                e = go(b, r[0])
                y = BAD if e is None or (len(r[1]) > 1 and r[1][1] > PMAX) else (r[1], e, B[own][a])
            if y not in num:
                num[y] = len(order); order.append(y)
            row.append(num[y])
        D.append(row)
    return minimize(D, A)


def bad_direct(w, t, top):
    c, M = w[0], w[1:]
    for _ in range(t):
        r = stack.pass_map(c, M)
        if r == 'HALT-BR':
            return True
        c, M = r
        if max([c] + M) > top:
            return True
    return False


def main(T, top):
    B, acc, rnd = [[0] * (top + 1)], set(), random.Random(1)
    for t in range(1, T + 1):
        B, acc = back(B, acc, top)
        hits = 0
        for _ in range(3000):
            w = [rnd.randint(1, 4)] + [rnd.choice([0, 1, 1, 1, 2, 3, 4]) for _ in range(rnd.randint(0, 11))]
            while len(w) > 1 and w[-1] == 0:
                w.pop()
            s = 0
            for a in w:
                s = B[s][a]
            hits += s in acc
            assert (s in acc) == bad_direct(w, t, top), (t, w)
        print(t, 'states', len(B), f'({hits} of 3000 random words in it)', flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
