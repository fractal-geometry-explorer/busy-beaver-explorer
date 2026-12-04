"""The levels behind the front as a carry counter, and the end-of-tape gadget.

Levels are (a, b) = (110)^a 11 (100)^b.  A reset of L1 sends one carry into L2 (see README, "The carry counter").
`carry` is the general rule for a carry into any level; `lstep_full` is the phase rule with it (it replaces
`frontmap.lstep`, which stops at two levels).  At the right end of the tape the rule does not apply: there the
exact machine is used, and `gadget_closure` shows that the end of the tape only ever takes four shapes.
"""
import frontmap as F

Z = (0, 0)


def isQ(L, j):
    """Q(m) = 11 11 11 11 (100)^m, parsed as (0,0),(0,0),(0,0),(0,m): the level (4, m - 2) spelled differently."""
    return j + 3 < len(L) and L[j] == Z and L[j + 1] == Z and L[j + 2] == Z and L[j + 3][0] == 0 and L[j + 3][1] >= 1


def width(L, j):
    return 4 if isQ(L, j) else 1


def absorbs(L, j):
    """Does a carry into level j stop there (a tick, a Q tick, or a borrow)?  None: the end of the tape decides."""
    if j >= len(L):
        return None
    if isQ(L, j):
        if L[j + 3][1] >= 4:
            return True
        b, jn = L[j + 3][1] - 2, j + 4
    else:
        b, jn = L[j][1], j + 1
    if b >= 2:
        return True
    if b == 0:
        return False
    n = absorbs(L, jn)
    return None if n is None else (not n)


def carry(L, j):
    """A carry into level j (list index).  The new level list, or None where the rule does not decide it."""
    if j >= len(L):
        return None
    if isQ(L, j):
        m = L[j + 3][1]
        if m >= 4:
            return L[:j] + [(6, m - 4)] + L[j + 4:]
        L = L[:j] + [(4, m - 2)] + L[j + 4:]
    a, b = L[j]
    if b >= 2:                                           # tick
        return L[:j] + [(a + 2, b - 2)] + L[j + 1:]
    n = absorbs(L, j + 1)
    if n is None:
        return None
    if b == 0:                                           # reset, the carry goes on
        new = ((6, a - 5) if a >= 6 else None) if n else ((2, a - 2) if a >= 2 else None)
        return None if new is None else carry(L[:j] + [new] + L[j + 1:], j + 1)
    if n:                                                # b = 1, the next level takes the carry
        return carry(L[:j] + [(2, a)] + L[j + 1:], j + 1)
    if j + 1 >= len(L) or isQ(L, j + 1):                 # borrow: b = 1 and the next level would reset too
        return None
    c, d = L[j + 1]
    n2 = absorbs(L, j + 2)
    if n2 is None:
        return None
    if not n2:
        rep = [(0, c + d)]
    elif d == 1:
        rep = [(0, c + 2)]
    elif d == 0 and c >= 2:
        rep = [Z, Z, Z, (0, c - 1)]                      # Q(c - 1)
    else:
        return None
    return carry(L[:j] + [(a, 0)] + rep + L[j + 2:], j + 1 + len(rep))


def l2resets(L):
    n = absorbs(L, 1)
    return n is not None and not n


def lstep_full(ls):
    """One phase on a level state (mode, par, y, levels, tail) with the general carry rule; None if undecided."""
    mode, par, y, L, tail = ls
    A, b = L[0]
    sh = 1 if l2resets(L) else 0                         # L1 resets one phase later when L2 resets too
    if b + sh >= 2:
        m1, p1, y1, t = F.step(mode, par, y)
        return (m1, p1, y1, [(A + 2 * t, b - 2 * t)] + L[1:], tail)
    be = b + sh
    if be < -2 or (mode == 'N' and be < -1):
        return None
    m1, p1, y1 = F.front_shift(mode, par, y, 2 if be >= 0 else 0)
    c = F.LEVEL_C[('N', be)] + (2 if m1 == 'E' else 0)
    M = carry(L, 1)
    if M is None:
        return None
    return (m1, p1, y1, [(c, A + b + 1 - sh - c)] + M[1:], tail)


def lbits(L, tail):
    """The tape behind the front as bits, trailing zeros dropped (parses of one tape compare equal)."""
    return (''.join('110' * a + '11' + '100' * b for a, b in L) + '110' * tail[0] + tail[1]).rstrip('0')


def same(x, g):
    return tuple(x[:3]) == tuple(g[:3]) and lbits(x[3], x[4]) == lbits(g[3], g[4])


# ---------------------------------------------------------------- the counter D alone
def rulecarry(E, tail):
    """A carry into L2 for levels E = L2, L3, ... by the rule (L1 resets: it is put at (0, 0))."""
    M = carry([Z] + E, 1)
    return None if M is None else (M[1:], tail)


def tmcarry(E, tail, front=('N', 2, 302), A=40):
    """The same carry by the exact machine: L1 = (A, 0) in front of E resets in the next phase(s)."""
    tm = F.state_of(front + ([(A, 0)] + E, tail))
    for _ in range(5):
        r = F.tm_next(tm)
        if r[0] in ('HALT', 'LIMIT'):
            return None
        tm = r[0]
        g = F.level_state(tm)
        if g is not None and g[3][0][1] >= 10:
            return [tuple(x) for x in g[3][1:]], tuple(g[4])
    return None


# ---------------------------------------------------------------- the end of the tape
def gadget_step(suf, tail, inp, left):
    """Input C (the level before resets) or B (it borrows: b = 1 and suf does not absorb) into the suffix.
    Returns (source, left', suffix', tail') with source 'rule' or 'TM', None if B is impossible."""
    E = [(left, 0 if inp == 'C' else 1)] + suf
    if inp == 'B' and absorbs(E, 1) is not False:
        return None
    r = rulecarry(E, tail)
    t = tmcarry(E, tail)
    if t is None:
        raise AssertionError(f'halt or no phase end: {E} {tail}')
    if r is not None and lbits(*r) != lbits(*t):
        raise AssertionError(f'carry rule disagrees: {E} {tail} {r} {t}')
    E2, t2 = r if r is not None else t
    return ('rule' if r is not None else 'TM', E[0], E2[0], list(E2[1:]), tuple(t2))


GADGET_START = ([(0, 6), (2, 2), (2, 2)], (3, '10111111'))


def gadget_closure(K=4, lefts=(8, 13, 60), log=print):
    """Shapes of the last K levels at the end of the tape, from GADGET_START, under every sequence of C and B
    inputs.  Inside a shape the carry rule decides each input; an input that reaches the end of the tape is run
    exactly, for several values of the level before, which must all give the same suffix.  Returns the shapes."""
    def trim(suf):
        grp, j = [], 0
        while j < len(suf):
            w = width(suf, j)
            grp.append(suf[j:j + w])
            j += w
        return [x for g in grp[-K:] for x in g]
    work, shapes = [GADGET_START], {}
    while work:
        suf, tail = work.pop()
        suf = trim(suf)
        key = lbits(suf, tail)
        if key in shapes:
            continue
        shapes[key] = (suf, tail)
        frontier, seen, ends = [(suf, tail, '')], set(), []
        while frontier:
            s, t, path = frontier.pop()
            k = lbits(s, t)
            if k in seen:
                continue
            seen.add(k)
            for inp in 'CB':
                res = [gadget_step(s, t, inp, a) for a in lefts]
                if res[0] is None:
                    continue
                if res[0][0] == 'TM':
                    if len({lbits(r[3], r[4]) for r in res}) != 1:
                        raise AssertionError(f'end event depends on the level before: {s} {t} {inp}')
                    ends.append((path + inp, [(r[1], r[2]) for r in res], res[-1][3], res[-1][4]))
                    work.append((res[-1][3], res[-1][4]))
                else:
                    frontier.append((res[0][3], res[0][4], path + inp))
        log(f'shape {suf} {tail}: {len(seen)} states')
        for p, lr, s2, t2 in ends:
            log(f'   {p}: run exactly, level before {lr[0][0]} -> {lr[0][1]}, ..., suffix {s2} {t2}')
    return shapes
