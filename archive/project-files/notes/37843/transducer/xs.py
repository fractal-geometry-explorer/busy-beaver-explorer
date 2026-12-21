"""One round of 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- as a crossing-sequence transducer on tokens.

Tape at a round start: LREG t1 ... tn RREG, tokens = maximal runs (01)^n and the cell words between them; LREG and
RREG are the blank ends.  The head starts on t1's first cell in state A; the round ends at the next event (state A,
reading 0, blank to the left), which is in LREG.  At each boundary the head crosses some number of times; the
crossing sequence lists the states after each crossing, alternating: leftward exits / rightward entries as seen from
the token on the right.  A token's behaviour: given its left crossing sequence, the possible right crossing sequences
(the states with which the head comes back from the right are guessed) and its new cells.
"""
import sys, os, itertools, functools, collections
K = int(os.environ.get('K', 4))
MAXC = int(os.environ.get('MAXC', 8))
STATES = 'ABCDEF'
T = {('A', 0): (1, 1, 'B'), ('A', 1): (0, -1, 'C'), ('B', 0): (1, 1, 'C'), ('B', 1): (0, 1, 'A'),
     ('C', 0): (1, -1, 'A'), ('C', 1): (0, -1, 'D'), ('D', 0): (1, -1, 'E'), ('D', 1): (0, 1, 'B'),
     ('E', 0): (1, 1, 'B'), ('E', 1): (1, -1, 'F'), ('F', 0): (0, -1, 'A'), ('F', 1): None}

def isrun(t): return type(t) is int or t in ('E', 'O')
def isword(t): return type(t) is str and t[0] in 'wW'
A1 = int(os.environ.get('A1', 4))
def ab1(v): return v if v <= A1 else ('O' if v % 2 else 'E')
def par(t): return t % 2 if type(t) is int else (1 if t == 'O' else 0)
def ab(v): return v if v <= K else ('O' if v % 2 else 'E')

def reps(t):
    """concrete values a run token stands for: (small ones, large ones)"""
    if type(t) is int: return [t], []
    p = par(t); b = K + 1 if (K + 1) % 2 == p else K + 2
    return [b, b + 2, b + 4], [1000 + p, 1236 + p]

class Halt(Exception): pass
class Loop(Exception): pass

def cells_to_items(cells):
    """canonical items: maximal runs [n] and literal cells"""
    out = []; i = 0
    while i < len(cells):
        if cells[i] == 0 and i + 1 < len(cells) and cells[i + 1] == 1:
            j = i
            while j + 1 < len(cells) and cells[j] == 0 and cells[j + 1] == 1: j += 2
            out.append([(j - i) // 2]); i = j
        else:
            out.append(cells[i]); i += 1
    return out

def tsim(cells, cl, start=False):
    """Simulate one token.  cl: left crossing sequence (states).  If start, the head begins on cell 0 in state A and
    cl = [p1, q2, p2, ...]; else cl = [q1, p1, q2, p2, ...] (enter from the left, exit to the left, ...).  A cl that ends
    with an entry means the head never leaves again to the left (it halts here or further right).
    Yields (kind, cr, newcells): kind 'ok' (the head's last crossing of the left boundary is its final exit), 'open'
    (the head left to the right for good: it halts further right), 'halt' (it halts in this token)."""
    n = len(cells)
    def run(c, pos, q, i, cr):
        steps = 0
        while True:
            if pos < 0:
                if i >= len(cl) or cl[i] != q: return
                i += 1
                if i == len(cl):
                    yield ('ok', tuple(cr), tuple(c)); return
                q = cl[i]; i += 1; pos = 0; continue
            if pos >= n:
                cr2 = cr + [q]
                if i == len(cl): yield ('open', tuple(cr2), tuple(c))
                if len(cr2) + 1 > MAXC: return
                for s in STATES:
                    yield from run(list(c), n - 1, s, i, cr2 + [s])
                return
            b = c[pos]; tr = T[(q, b)]
            if tr is None:
                if i == len(cl): yield ('halt', tuple(cr), tuple(c))
                return
            w, d, q = tr; c[pos] = w; pos += d; steps += 1
            if steps > 200000: raise Loop(('steps', cl))
    if start:
        yield from run(list(cells), 0, 'A', 0, [])
    else:
        if not cl: yield ('ok', (), tuple(cells)); return
        yield from run(list(cells), 0, cl[0], 1, [])

def lreg_behaviours(maxlen=MAXC):
    """LREG: blank cells to the left.  The head enters from the right (state guessed), may leave to the right, and
    the round ends at an event here.  Returns (kind, crossing sequence at boundary 0 as t1 sees it [p1, q2, p2, ...],
    output cells from the event cell on); kind 'ok' (event), 'open' (left to the right for good), 'halt'."""
    out = []
    W = 40
    def run(c, pos, q, seq):
        steps = 0
        while True:
            if pos >= W:
                seq2 = seq + [q]
                out.append(('open', tuple(seq2), ()))
                if len(seq2) + 1 > maxlen: return
                for s in STATES: run(list(c), W - 1, s, seq2 + [s])
                return
            if pos < 0: raise Loop('lreg too small')
            if q == 'A' and c[pos] == 0 and all(x == 0 for x in c[:pos]):
                out.append(('ok', tuple(seq), tuple(c[pos:]))); return
            tr = T[(q, c[pos])]
            if tr is None: out.append(('halt', tuple(seq), ())); return
            w, d, q = tr; c[pos] = w; pos += d; steps += 1
            if steps > 10000: return
    for s in STATES: run([0] * W, W - 1, s, [s])
    return out

def rreg_halts(cl):
    return any(k == 'halt' for k, cr, c in tsim([0] * 60, list(cl)))

def rreg_ok(cl):
    """RREG: blank cells to the right.  cl = [q1, p1, q2, p2, ...]; the head must never leave to the right for good.
    Returns the new cells (trailing zeros dropped) or None."""
    W = 60
    res = list(tsim([0] * W, list(cl)))
    outs = set()
    for kind, cr, c in res:
        if kind != 'ok' or cr: continue
        c = list(c)
        while c and c[-1] == 0: c.pop()
        outs.add(tuple(c))
    return outs

# ---- abstract items and output canonicalisation ----
def aadd(a, b):
    if type(a) is int and type(b) is int:
        return ab(a + b)
    return 'O' if (par(a) + par(b)) % 2 else 'E'

def tok_cells(t, v=None):
    if t == '|': return [0, 0, 1, 1, 0]
    if type(t) is str and t[0] == 'w': return [int(ch) for ch in t[1:]]
    if type(t) is str and t[0] == 'W': return [1] * v + [0] * (len(t) - 2)
    return [0, 1] * v

def wreps(t):
    p = 1 if t[1] == 'O' else 0
    sm = [v for v in range(A1 + 1, A1 + 7) if v % 2 == p]
    return sm, [40 + p, 62 + p]

@functools.lru_cache(maxsize=None)
def behaviours(t, cl, start=False):
    """frozenset of (cr, out) where out is a tuple of abstract items (runs as ('R', value) and cells 0/1)."""
    res = set()
    if t == '|' or (type(t) is str and t[0] == 'w'):
        for k, cr, c in tsim(tok_cells(t), cl, start):
            res.add((k, cr, tuple(absitems(c, None))))
        return frozenset(res)
    small, large = wreps(t) if (type(t) is str and t[0] == 'W') else reps(t)
    for v in small:
        for k, cr, c in tsim(tok_cells(t, v), cl, start):
            res.add((k, cr, tuple(absitems(c, None))))
    if large:
        sets = []
        for v in large:
            sets.append({(k, cr, tuple(absitems(c, v))) for k, cr, c in tsim(tok_cells(t, v), cl, start)})
        if sets[0] != sets[1]: raise Loop(('nonuniform', t, cl, sets[0] ^ sets[1]))
        res |= sets[0]
    return frozenset(res)

def absitems(c, big):
    """items of the token's new cells, with runs abstracted (big: the rep, so runs within 10 of it are abstract)"""
    out = []
    for x in cells_to_items(list(c)):
        if type(x) is list: out.append(('R', ab(x[0])))
        else: out.append(x)
    # long blocks of literal 1s become ('ONES', class)
    res = []; i = 0
    while i < len(out):
        if out[i] == 1:
            j = i
            while j < len(out) and out[j] == 1: j += 1
            if j - i > A1: res.append(('ONES', ab1(j - i)))
            else: res += [1] * (j - i)
            i = j
        else: res.append(out[i]); i += 1
    return res

if __name__ == '__main__':
    lb = lreg_behaviours()
    print(len(lb), 'LREG behaviours, e.g.', lb[:5])
    for t in [3, 'E', 'w0', 'w10', 'w110', 1]:
        b = behaviours(t, ('A', 'A'))  # q1=A enter, p1=A exit
        print(t, len(b), list(b)[:3])
